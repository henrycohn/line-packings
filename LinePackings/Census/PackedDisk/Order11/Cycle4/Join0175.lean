module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0700
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0701
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0702
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0703
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0174

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a28000 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0700.g28000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28001 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0700.g28001 ⟨trivial, trivial, trivial, trivial⟩

theorem a28002 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0700.g28002 ⟨trivial, trivial, a28001, trivial⟩

theorem a28003 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0700.g28003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28004 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0700.g28004 ⟨trivial, trivial, a28003, trivial⟩

theorem a28005 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0700.g28005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28006 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0700.g28006 ⟨trivial, trivial, a28005, trivial⟩

theorem a28007 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0700.g28007 ⟨trivial, a28006, trivial⟩

theorem a28008 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0700.g28008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28009 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0700.g28009 ⟨a28008, a28007, trivial, a28004, trivial⟩

theorem a28010 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0700.g28010 ⟨trivial, a28009, trivial⟩

theorem a28011 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0700.g28011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28012 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0700.g28012 ⟨a28011, trivial⟩

theorem a28013 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0700.g28013 ⟨a28012, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28014 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 10 Block0700.g28014 ⟨a28013, a28010, a28002, trivial, a28000, trivial, a27999, trivial⟩

theorem a28015 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 1 Block0700.g28015 ⟨a28014, a27993, a27965, a27960, a27959, trivial, trivial⟩

theorem a28016 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0700.g28016 ⟨a28015, a27957, trivial, trivial⟩

theorem a28017 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0700.g28017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28018 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0700.g28018 ⟨a28017, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28019 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0700.g28019 ⟨a28018, trivial, trivial⟩

theorem a28020 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0700.g28020 ⟨trivial, trivial, trivial⟩

theorem a28021 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0700.g28021 ⟨a28020, trivial⟩

theorem a28022 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0700.g28022 ⟨trivial, trivial, trivial, trivial⟩

theorem a28023 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0700.g28023 ⟨a28022, a28021, a28019, trivial⟩

theorem a28024 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0700.g28024 ⟨trivial, trivial, trivial, trivial⟩

theorem a28025 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0700.g28025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28026 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0700.g28026 ⟨a28025, trivial, trivial, trivial, trivial⟩

theorem a28027 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0700.g28027 ⟨a28026, a28024, trivial⟩

theorem a28028 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0700.g28028 ⟨trivial, trivial, trivial⟩

theorem a28029 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0700.g28029 ⟨trivial, trivial, trivial⟩

theorem a28030 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0700.g28030 ⟨trivial, trivial, trivial⟩

theorem a28031 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0700.g28031 ⟨trivial, a28030, trivial⟩

theorem a28032 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0700.g28032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28033 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0700.g28033 ⟨a28032, a28031, trivial, trivial, trivial, trivial⟩

theorem a28034 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0700.g28034 ⟨a28033, a28029, a28028, trivial⟩

theorem a28035 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0700.g28035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28036 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0700.g28036 ⟨a28035, trivial, trivial, trivial⟩

theorem a28037 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0700.g28037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28038 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0700.g28038 ⟨a28037, trivial, trivial, a28036, trivial⟩

theorem a28039 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0700.g28039 ⟨a28038, a28034, trivial⟩

theorem a28040 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0701.g28040 ⟨trivial, a28039, trivial⟩

theorem a28041 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0701.g28041 ⟨trivial, trivial, trivial, trivial⟩

theorem a28042 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0701.g28042 ⟨a28041, a28040, a28027, trivial⟩

theorem a28043 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0701.g28043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28044 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0701.g28044 ⟨a28043, trivial, trivial, trivial⟩

theorem a28045 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0701.g28045 ⟨a28044, trivial⟩

theorem a28046 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0701.g28046 ⟨trivial, trivial, trivial, trivial⟩

theorem a28047 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0701.g28047 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28048 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0701.g28048 ⟨a28047, a28046, trivial⟩

theorem a28049 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0701.g28049 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28050 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0701.g28050 ⟨a28049, a28048, a28045, trivial⟩

theorem a28051 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0701.g28051 ⟨trivial, trivial, trivial, trivial⟩

theorem a28052 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0701.g28052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28053 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0701.g28053 ⟨trivial, a28052, trivial⟩

theorem a28054 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0701.g28054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28055 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0701.g28055 ⟨a28054, a28053, trivial, trivial, trivial, trivial, a28051, trivial⟩

theorem a28056 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0701.g28056 ⟨a28055, a28050, trivial⟩

theorem a28057 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0701.g28057 ⟨trivial, trivial, trivial, trivial⟩

theorem a28058 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0701.g28058 ⟨trivial, trivial, a28057, trivial⟩

theorem a28059 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0701.g28059 ⟨trivial, trivial, trivial, trivial⟩

theorem a28060 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0701.g28060 ⟨trivial, trivial, trivial, trivial⟩

theorem a28061 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0701.g28061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28062 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0701.g28062 ⟨a28061, trivial, trivial, trivial⟩

theorem a28063 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0701.g28063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28064 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0701.g28064 ⟨a28063, trivial, trivial, trivial⟩

theorem a28065 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0701.g28065 ⟨trivial, a28064, trivial⟩

theorem a28066 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0701.g28066 ⟨trivial, trivial, trivial, trivial⟩

theorem a28067 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0701.g28067 ⟨trivial, trivial, trivial, trivial, trivial, a28066, trivial⟩

theorem a28068 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0701.g28068 ⟨a28067, a28065, a28062, trivial⟩

theorem a28069 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0701.g28069 ⟨trivial, a28068, trivial⟩

theorem a28070 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0701.g28070 ⟨trivial, a28069, a28060, trivial⟩

theorem a28071 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0701.g28071 ⟨trivial, trivial, trivial, trivial⟩

theorem a28072 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0701.g28072 ⟨trivial, a28071, trivial⟩

theorem a28073 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0701.g28073 ⟨trivial, trivial, trivial⟩

theorem a28074 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0701.g28074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28075 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0701.g28075 ⟨a28074, a28073, a28072, trivial⟩

theorem a28076 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0701.g28076 ⟨trivial, trivial, trivial⟩

theorem a28077 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0701.g28077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28078 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0701.g28078 ⟨a28077, trivial, a28076, trivial⟩

theorem a28079 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0701.g28079 ⟨trivial, a28078, trivial⟩

theorem a28080 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28080 ⟨trivial, trivial, trivial, trivial⟩

theorem a28081 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0702.g28081 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28082 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28082 ⟨trivial, a28081, trivial⟩

theorem a28083 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0702.g28083 ⟨trivial, a28082, trivial, trivial, trivial, trivial, a28080, trivial⟩

theorem a28084 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0702.g28084 ⟨a28083, a28079, a28075, trivial⟩

theorem a28085 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28085 ⟨trivial, a28084, trivial⟩

theorem a28086 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28086 ⟨trivial, trivial, trivial, trivial⟩

theorem a28087 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0702.g28087 ⟨trivial, trivial, a28086, trivial⟩

theorem a28088 : GoodAt (mkPar 11 4) tab11 [3, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28088 ⟨trivial, trivial, trivial, trivial⟩

theorem a28089 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0702.g28089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28090 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28090 ⟨trivial, a28089, trivial⟩

theorem a28091 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0702.g28091 ⟨trivial, a28090, trivial, trivial, trivial⟩

theorem a28092 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28092 ⟨trivial, a28091, trivial⟩

theorem a28093 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0702.g28093 ⟨trivial, a28092, trivial, trivial⟩

theorem a28094 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28094 ⟨trivial, trivial, trivial, trivial⟩

theorem a28095 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28095 ⟨trivial, trivial, trivial, trivial⟩

theorem a28096 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28096 ⟨trivial, a28095, trivial⟩

theorem a28097 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0702.g28097 ⟨trivial, a28096, trivial, a28094, trivial⟩

theorem a28098 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28098 ⟨trivial, a28097, trivial⟩

theorem a28099 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0702.g28099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28100 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 22 Block0702.g28100 ⟨a28099, a28098, a28093, trivial, a28088, trivial, trivial, a28087, trivial⟩

theorem a28101 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0702.g28101 ⟨a28100, a28085, a28070, a28059, a28058, trivial, a28056, trivial⟩

theorem a28102 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0702.g28102 ⟨a28101, a28042, trivial, trivial⟩

theorem a28103 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28103 ⟨trivial, trivial, trivial, trivial⟩

theorem a28104 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0702.g28104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28105 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0702.g28105 ⟨a28104, a28103, trivial, trivial⟩

theorem a28106 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28106 ⟨trivial, a28105, trivial⟩

theorem a28107 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0702.g28107 ⟨a28106, a28102, trivial⟩

theorem a28108 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0702.g28108 ⟨trivial, trivial, trivial⟩

theorem a28109 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0702.g28109 ⟨trivial, a28108, trivial, trivial, trivial⟩

theorem a28110 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0702.g28110 ⟨trivial, trivial, a28109, trivial, trivial⟩

theorem a28111 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28111 ⟨trivial, trivial, trivial, trivial⟩

theorem a28112 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28112 ⟨trivial, a28111, trivial⟩

theorem a28113 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0702.g28113 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28114 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0702.g28114 ⟨trivial, trivial, trivial, a28113, trivial, trivial⟩

theorem a28115 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28115 ⟨trivial, trivial, trivial, trivial⟩

theorem a28116 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0702.g28116 ⟨trivial, a28115, trivial⟩

theorem a28117 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0702.g28117 ⟨trivial, a28116, trivial, trivial, trivial⟩

theorem a28118 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0702.g28118 ⟨trivial, trivial, trivial, trivial⟩

theorem a28119 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0702.g28119 ⟨trivial, trivial, a28118, trivial⟩

theorem a28120 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28120 ⟨trivial, a28119, trivial⟩

theorem a28121 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0703.g28121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28122 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0703.g28122 ⟨a28121, a28120, a28117, a28114, trivial, trivial, trivial, a28112, trivial⟩

theorem a28123 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0703.g28123 ⟨a28122, a28110, trivial, trivial⟩

theorem a28124 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0703.g28124 ⟨trivial, trivial, trivial, trivial⟩

theorem a28125 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0703.g28125 ⟨trivial, trivial, trivial, trivial⟩

theorem a28126 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0703.g28126 ⟨trivial, trivial, a28125, trivial⟩

theorem a28127 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0703.g28127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28128 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0703.g28128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28129 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0703.g28129 ⟨a28128, trivial, trivial, trivial⟩

theorem a28130 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28130 ⟨trivial, a28129, trivial⟩

theorem a28131 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0703.g28131 ⟨trivial, trivial, trivial, trivial⟩

theorem a28132 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0703.g28132 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28133 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0703.g28133 ⟨a28132, a28131, a28130, trivial⟩

theorem a28134 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0703.g28134 ⟨trivial, trivial, trivial, trivial⟩

theorem a28135 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0703.g28135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28136 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 62 Block0703.g28136 ⟨a28135, trivial, trivial, trivial, trivial, trivial, a28134, trivial⟩

theorem a28137 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0703.g28137 ⟨a28136, a28133, trivial⟩

theorem a28138 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28138 ⟨trivial, a28137, trivial⟩

theorem a28139 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0703.g28139 ⟨trivial, trivial, trivial, trivial⟩

theorem a28140 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28140 ⟨trivial, a28139, trivial⟩

theorem a28141 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0703.g28141 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28142 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0703.g28142 ⟨trivial, trivial, trivial, trivial⟩

theorem a28143 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0703.g28143 ⟨trivial, trivial, a28142, trivial⟩

theorem a28144 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28144 ⟨trivial, a28143, trivial⟩

theorem a28145 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0703.g28145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28146 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0703.g28146 ⟨a28145, a28144, trivial, a28141, trivial, trivial, trivial, a28140, trivial⟩

theorem a28147 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0703.g28147 ⟨a28146, a28138, a28127, trivial, trivial⟩

theorem a28148 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0703.g28148 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28149 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28149 ⟨trivial, a28148, trivial⟩

theorem a28150 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0703.g28150 ⟨a28149, a28147, trivial⟩

theorem a28151 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0703.g28151 ⟨trivial, trivial, trivial, trivial⟩

theorem a28152 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28152 ⟨trivial, a28151, trivial⟩

theorem a28153 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28153 ⟨trivial, a28152, trivial⟩

theorem a28154 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0703.g28154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28155 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0703.g28155 ⟨a28154, a28153, trivial, trivial, trivial⟩

theorem a28156 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0703.g28156 ⟨trivial, trivial, trivial, trivial⟩

theorem a28157 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0703.g28157 ⟨trivial, trivial, a28156, trivial⟩

theorem a28158 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0703.g28158 ⟨trivial, a28157, trivial⟩

theorem a28159 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 3, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0703.g28159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
