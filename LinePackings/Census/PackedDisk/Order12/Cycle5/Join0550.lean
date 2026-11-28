module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2200
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2201
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2202
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2203
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0549

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a88000 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2200.g88000 ⟨a87999, trivial⟩

theorem a88001 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2200.g88001 ⟨trivial, a88000, trivial⟩

theorem a88002 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2200.g88002 ⟨trivial, trivial, trivial⟩

theorem a88003 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2200.g88003 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2200.g88004 ⟨a88003, trivial, trivial, a88002, trivial⟩

theorem a88005 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2200.g88005 ⟨a88004, a88001, trivial⟩

theorem a88006 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2200.g88006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88007 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2200.g88007 ⟨a88006, trivial, trivial, trivial⟩

theorem a88008 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2200.g88008 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88009 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2200.g88009 ⟨a88008, trivial, trivial⟩

theorem a88010 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2200.g88010 ⟨a88009, trivial⟩

theorem a88011 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2200.g88011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88012 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2200.g88012 ⟨trivial, trivial, trivial, trivial⟩

theorem a88013 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2200.g88013 ⟨a88012, trivial⟩

theorem a88014 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2200.g88014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88015 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2200.g88015 ⟨a88014, a88013, trivial, trivial, trivial, trivial, a88011, trivial⟩

theorem a88016 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2200.g88016 ⟨a88015, a88010, trivial, trivial, a88007, trivial⟩

theorem a88017 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2200.g88017 ⟨a88016, a88005, trivial⟩

theorem a88018 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2200.g88018 ⟨trivial, trivial, trivial⟩

theorem a88019 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2200.g88019 ⟨a88018, a88017, trivial⟩

theorem a88020 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2200.g88020 ⟨trivial, trivial, trivial⟩

theorem a88021 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2200.g88021 ⟨trivial, trivial, trivial, trivial⟩

theorem a88022 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2200.g88022 ⟨trivial, trivial, trivial⟩

theorem a88023 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2200.g88023 ⟨trivial, a88022, trivial⟩

theorem a88024 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2200.g88024 ⟨trivial, a88023, a88021, a88020, trivial⟩

theorem a88025 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2200.g88025 ⟨a88024, a88019, a87995, a87968, trivial⟩

theorem a88026 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2200.g88026 ⟨trivial, trivial, trivial, trivial⟩

theorem a88027 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2200.g88027 ⟨trivial, a88026, trivial⟩

theorem a88028 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2200.g88028 ⟨a88027, trivial⟩

theorem a88029 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2200.g88029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88030 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2200.g88030 ⟨trivial, a88029, trivial⟩

theorem a88031 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2200.g88031 ⟨trivial, a88030, trivial, trivial⟩

theorem a88032 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2200.g88032 ⟨trivial, a88031, trivial⟩

theorem a88033 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2200.g88033 ⟨a88032, trivial⟩

theorem a88034 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2200.g88034 ⟨a88033, a88028, trivial⟩

theorem a88035 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2200.g88035 ⟨a88034, trivial⟩

theorem a88036 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2200.g88036 ⟨a88035, trivial⟩

theorem a88037 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2200.g88037 ⟨trivial, trivial, trivial, trivial⟩

theorem a88038 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2200.g88038 ⟨a88037, trivial⟩

theorem a88039 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2200.g88039 ⟨trivial, a88038, trivial, trivial, trivial, trivial⟩

theorem a88040 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2201.g88040 ⟨a88039, trivial, trivial, trivial, trivial⟩

theorem a88041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2201.g88041 ⟨a88040, trivial, trivial⟩

theorem a88042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2201.g88042 ⟨a88041, a88036, trivial⟩

theorem a88043 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2201.g88043 ⟨trivial, trivial, trivial, trivial⟩

theorem a88044 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2201.g88044 ⟨a88043, trivial⟩

theorem a88045 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2201.g88045 ⟨trivial, a88044, trivial, trivial, trivial⟩

theorem a88046 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2201.g88046 ⟨a88045, trivial, trivial⟩

theorem a88047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2201.g88047 ⟨a88046, trivial⟩

theorem a88048 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2201.g88048 ⟨trivial, a88047, trivial⟩

theorem a88049 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2201.g88049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88050 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2201.g88050 ⟨a88049, trivial, trivial, trivial, trivial⟩

theorem a88051 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2201.g88051 ⟨a88050, a88048, trivial⟩

theorem a88052 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2201.g88052 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88053 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2201.g88053 ⟨a88052, a88051, trivial⟩

theorem a88054 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2201.g88054 ⟨trivial, trivial, trivial⟩

theorem a88055 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2201.g88055 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88056 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2201.g88056 ⟨a88055, a88054, trivial⟩

theorem a88057 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2201.g88057 ⟨a88056, trivial⟩

theorem a88058 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2201.g88058 ⟨trivial, trivial, trivial, trivial⟩

theorem a88059 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2201.g88059 ⟨trivial, trivial, trivial⟩

theorem a88060 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2201.g88060 ⟨trivial, a88059, trivial⟩

theorem a88061 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2201.g88061 ⟨trivial, a88060, trivial, trivial⟩

theorem a88062 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2201.g88062 ⟨trivial, trivial, trivial, trivial⟩

theorem a88063 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2201.g88063 ⟨a88062, trivial⟩

theorem a88064 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2201.g88064 ⟨trivial, trivial, trivial, trivial⟩

theorem a88065 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2201.g88065 ⟨a88064, trivial⟩

theorem a88066 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2201.g88066 ⟨trivial, a88065, trivial, trivial⟩

theorem a88067 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2201.g88067 ⟨trivial, trivial, a88066, trivial, trivial, trivial, trivial, trivial⟩

theorem a88068 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2201.g88068 ⟨a88067, a88063, a88061, trivial, trivial, a88058, trivial⟩

theorem a88069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2201.g88069 ⟨a88068, a88057, trivial, trivial, a88053, trivial⟩

theorem a88070 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2201.g88070 ⟨a88069, a88042, trivial⟩

theorem a88071 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2201.g88071 ⟨trivial, trivial, trivial, trivial⟩

theorem a88072 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2201.g88072 ⟨trivial, a88071, trivial⟩

theorem a88073 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2201.g88073 ⟨trivial, a88072, trivial, trivial⟩

theorem a88074 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2201.g88074 ⟨a88073, trivial⟩

theorem a88075 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2201.g88075 ⟨trivial, a88074, trivial⟩

theorem a88076 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2201.g88076 ⟨trivial, a88075, trivial, trivial, trivial⟩

theorem a88077 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2201.g88077 ⟨a88076, trivial, trivial⟩

theorem a88078 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2201.g88078 ⟨a88077, trivial, trivial⟩

theorem a88079 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2201.g88079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88080 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2202.g88080 ⟨a88079, trivial, trivial, trivial, trivial⟩

theorem a88081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2202.g88081 ⟨a88080, trivial, trivial, trivial, trivial⟩

theorem a88082 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2202.g88082 ⟨a88081, a88078, trivial⟩

theorem a88083 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2202.g88083 ⟨trivial, trivial, trivial, trivial⟩

theorem a88084 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2202.g88084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88085 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2202.g88085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88086 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2202.g88086 ⟨a88085, trivial, trivial, trivial, trivial, a88084, trivial⟩

theorem a88087 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2202.g88087 ⟨a88086, trivial, trivial, a88083, trivial⟩

theorem a88088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2202.g88088 ⟨a88087, a88082, trivial⟩

theorem a88089 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2202.g88089 ⟨a88088, trivial⟩

theorem a88090 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2202.g88090 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88091 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2202.g88091 ⟨a88090, trivial, trivial⟩

theorem a88092 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2202.g88092 ⟨a88091, trivial, trivial⟩

theorem a88093 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2202.g88093 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88094 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2202.g88094 ⟨a88093, a88092, trivial⟩

theorem a88095 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2202.g88095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2202.g88096 ⟨a88095, trivial, trivial⟩

theorem a88097 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2202.g88097 ⟨trivial, a88096, trivial⟩

theorem a88098 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2202.g88098 ⟨trivial, trivial, trivial, trivial⟩

theorem a88099 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2202.g88099 ⟨trivial, a88098, trivial⟩

theorem a88100 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2202.g88100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88101 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2202.g88101 ⟨a88100, a88099, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88102 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2202.g88102 ⟨a88101, a88097, a88094, trivial⟩

theorem a88103 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2202.g88103 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88104 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2202.g88104 ⟨a88103, trivial, trivial⟩

theorem a88105 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2202.g88105 ⟨trivial, trivial, trivial⟩

theorem a88106 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2202.g88106 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88107 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2202.g88107 ⟨a88106, a88105, trivial⟩

theorem a88108 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2202.g88108 ⟨trivial, a88107, trivial⟩

theorem a88109 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2202.g88109 ⟨trivial, a88108, a88104, trivial⟩

theorem a88110 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2202.g88110 ⟨trivial, trivial, trivial⟩

theorem a88111 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2202.g88111 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88112 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2202.g88112 ⟨a88111, a88110, trivial⟩

theorem a88113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2202.g88113 ⟨trivial, trivial, trivial⟩

theorem a88114 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2202.g88114 ⟨trivial, a88113, trivial⟩

theorem a88115 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2202.g88115 ⟨trivial, trivial, trivial, trivial⟩

theorem a88116 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2202.g88116 ⟨trivial, a88115, trivial⟩

theorem a88117 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2202.g88117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88118 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2202.g88118 ⟨a88117, a88116, trivial, trivial, trivial, trivial⟩

theorem a88119 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2202.g88119 ⟨a88118, a88114, a88112, trivial⟩

theorem a88120 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2203.g88120 ⟨a88119, trivial⟩

theorem a88121 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2203.g88121 ⟨trivial, trivial, trivial, trivial⟩

theorem a88122 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2203.g88122 ⟨trivial, trivial, trivial⟩

theorem a88123 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2203.g88123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88124 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2203.g88124 ⟨a88123, a88122, trivial, a88121, trivial⟩

theorem a88125 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2203.g88125 ⟨trivial, trivial, trivial, trivial⟩

theorem a88126 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2203.g88126 ⟨trivial, trivial, trivial, trivial⟩

theorem a88127 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2203.g88127 ⟨trivial, a88126, trivial⟩

theorem a88128 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2203.g88128 ⟨trivial, a88127, a88125, trivial⟩

theorem a88129 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2203.g88129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88130 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2203.g88130 ⟨a88129, trivial⟩

theorem a88131 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2203.g88131 ⟨trivial, trivial, trivial, trivial⟩

theorem a88132 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 447 Block2203.g88132 ⟨trivial, trivial, a88131, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88133 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2203.g88133 ⟨a88132, a88130, a88128, trivial, trivial, trivial, trivial, a88124, trivial⟩

theorem a88134 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2203.g88134 ⟨a88133, a88120, a88109, trivial, trivial, a88102, trivial⟩

theorem a88135 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2203.g88135 ⟨a88134, a88089, a88070, trivial⟩

theorem a88136 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2203.g88136 ⟨trivial, trivial, trivial⟩

theorem a88137 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2203.g88137 ⟨trivial, trivial, trivial⟩

theorem a88138 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2203.g88138 ⟨trivial, a88137, trivial⟩

theorem a88139 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2203.g88139 ⟨trivial, trivial, trivial, trivial⟩

theorem a88140 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2203.g88140 ⟨trivial, a88139, trivial⟩

theorem a88141 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2203.g88141 ⟨trivial, a88140, trivial, trivial, trivial, trivial, trivial⟩

theorem a88142 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2203.g88142 ⟨a88141, a88138, a88136, trivial⟩

theorem a88143 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2203.g88143 ⟨trivial, a88142, trivial⟩

theorem a88144 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2203.g88144 ⟨a88143, trivial⟩

theorem a88145 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2203.g88145 ⟨trivial, trivial, trivial⟩

theorem a88146 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2203.g88146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88147 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2203.g88147 ⟨a88146, trivial, a88145, trivial⟩

theorem a88148 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2203.g88148 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88149 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2203.g88149 ⟨a88148, trivial, trivial⟩

theorem a88150 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2203.g88150 ⟨trivial, trivial, trivial⟩

theorem a88151 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2203.g88151 ⟨a88150, trivial⟩

theorem a88152 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2203.g88152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88153 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2203.g88153 ⟨a88152, a88151, a88149, trivial⟩

theorem a88154 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2203.g88154 ⟨trivial, a88153, trivial⟩

theorem a88155 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2203.g88155 ⟨trivial, a88154, a88147, trivial⟩

theorem a88156 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2203.g88156 ⟨a88155, a88144, a88135, trivial⟩

theorem a88157 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2203.g88157 ⟨trivial, trivial, trivial, trivial⟩

theorem a88158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2203.g88158 ⟨trivial, a88157, trivial⟩

theorem a88159 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2203.g88159 ⟨a88158, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
