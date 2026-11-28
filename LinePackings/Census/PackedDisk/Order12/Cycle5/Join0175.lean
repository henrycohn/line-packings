module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0700
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0701
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0702
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0703
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0174

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a28000 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28000 ⟨trivial, a27999, trivial⟩

theorem a28001 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0700.g28001 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28002 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0700.g28002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28003 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28003 ⟨trivial, a28002, trivial⟩

theorem a28004 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0700.g28004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28005 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0700.g28005 ⟨a28004, a28003, a28001, trivial, a28000, trivial, trivial, trivial, a27998, trivial⟩

theorem a28006 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0700.g28006 ⟨a28005, trivial, a27994, a27989, trivial, trivial⟩

theorem a28007 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0700.g28007 ⟨trivial, trivial, trivial⟩

theorem a28008 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0700.g28008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28009 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0700.g28009 ⟨trivial, trivial, a28008, trivial⟩

theorem a28010 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0700.g28010 ⟨trivial, trivial, trivial, trivial⟩

theorem a28011 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0700.g28011 ⟨trivial, trivial, a28010, trivial⟩

theorem a28012 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0700.g28012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28013 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28013 ⟨trivial, a28012, trivial⟩

theorem a28014 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0700.g28014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28015 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28015 ⟨trivial, a28014, trivial⟩

theorem a28016 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0700.g28016 ⟨trivial, trivial, a28015, trivial⟩

theorem a28017 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0700.g28017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28018 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 126 Block0700.g28018 ⟨a28017, trivial, trivial, trivial, trivial, trivial, trivial, a28016, trivial⟩

theorem a28019 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0700.g28019 ⟨a28018, trivial, a28013, trivial, trivial⟩

theorem a28020 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28020 ⟨trivial, a28019, trivial⟩

theorem a28021 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0700.g28021 ⟨trivial, trivial, trivial⟩

theorem a28022 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0700.g28022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28023 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 13 Block0700.g28023 ⟨a28022, trivial, trivial, a28021, trivial, trivial⟩

theorem a28024 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0700.g28024 ⟨trivial, trivial, trivial, trivial⟩

theorem a28025 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0700.g28025 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28026 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28026 ⟨trivial, a28025, trivial⟩

theorem a28027 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0700.g28027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28028 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 110 Block0700.g28028 ⟨a28027, a28026, trivial, trivial, a28024, trivial, trivial, trivial, a28023, trivial⟩

theorem a28029 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0700.g28029 ⟨a28028, a28020, a28011, a28009, trivial, trivial⟩

theorem a28030 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28030 ⟨trivial, a28029, trivial⟩

theorem a28031 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0700.g28031 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28032 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28032 ⟨trivial, a28031, trivial⟩

theorem a28033 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0700.g28033 ⟨trivial, a28032, trivial, trivial, trivial, trivial, trivial⟩

theorem a28034 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0700.g28034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28035 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28035 ⟨trivial, a28034, trivial⟩

theorem a28036 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0700.g28036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28037 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0700.g28037 ⟨a28036, a28035, trivial, trivial, trivial, trivial, trivial⟩

theorem a28038 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0700.g28038 ⟨trivial, a28037, trivial⟩

theorem a28039 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0700.g28039 ⟨trivial, a28038, trivial, trivial, trivial, trivial, trivial, trivial, a28033, trivial⟩

theorem a28040 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0701.g28040 ⟨a28039, a28030, a28007, trivial, trivial, trivial, a28006, trivial⟩

theorem a28041 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0701.g28041 ⟨a28040, a27986, a27872, trivial, trivial⟩

theorem a28042 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0701.g28042 ⟨trivial, trivial, trivial, trivial⟩

theorem a28043 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0701.g28043 ⟨trivial, a28042, trivial⟩

theorem a28044 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0701.g28044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0701.g28045 ⟨a28044, trivial, a28043, trivial, trivial⟩

theorem a28046 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0701.g28046 ⟨trivial, a28045, trivial⟩

theorem a28047 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0701.g28047 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28048 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0701.g28048 ⟨trivial, a28047, trivial⟩

theorem a28049 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0701.g28049 ⟨trivial, a28048, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28050 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0701.g28050 ⟨a28049, a28046, trivial, trivial, trivial⟩

theorem a28051 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0701.g28051 ⟨trivial, a28050, trivial⟩

theorem a28052 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0701.g28052 ⟨a28051, a28041, trivial⟩

theorem a28053 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0701.g28053 ⟨trivial, trivial, trivial, trivial⟩

theorem a28054 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0701.g28054 ⟨trivial, trivial, a28053, trivial⟩

theorem a28055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0701.g28055 ⟨trivial, trivial, trivial, trivial⟩

theorem a28056 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0701.g28056 ⟨trivial, a28055, trivial⟩

theorem a28057 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0701.g28057 ⟨trivial, a28056, a28054, trivial⟩

theorem a28058 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0701.g28058 ⟨trivial, trivial, trivial, trivial⟩

theorem a28059 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0701.g28059 ⟨trivial, trivial, a28058, trivial⟩

theorem a28060 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0701.g28060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28061 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0701.g28061 ⟨a28060, trivial, trivial, trivial⟩

theorem a28062 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0701.g28062 ⟨trivial, a28061, trivial⟩

theorem a28063 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0701.g28063 ⟨trivial, a28062, a28059, a28057, trivial⟩

theorem a28064 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0701.g28064 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28065 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0701.g28065 ⟨trivial, a28064, trivial⟩

theorem a28066 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0701.g28066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28067 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0701.g28067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a28066, trivial⟩

theorem a28068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0701.g28068 ⟨a28067, a28065, trivial, trivial⟩

theorem a28069 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0701.g28069 ⟨trivial, trivial, a28068, trivial⟩

theorem a28070 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0701.g28070 ⟨trivial, trivial, trivial, trivial⟩

theorem a28071 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0701.g28071 ⟨trivial, trivial, trivial, trivial⟩

theorem a28072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 26 Block0701.g28072 ⟨trivial, trivial, a28071, trivial, a28070, trivial⟩

theorem a28073 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0701.g28073 ⟨trivial, trivial, trivial, trivial⟩

theorem a28074 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0701.g28074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28075 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0701.g28075 ⟨a28074, a28073, a28072, trivial⟩

theorem a28076 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0701.g28076 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28077 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0701.g28077 ⟨trivial, a28076, trivial⟩

theorem a28078 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0701.g28078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28079 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0701.g28079 ⟨a28078, trivial, a28077, trivial, trivial⟩

theorem a28080 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0702.g28080 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28081 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0702.g28081 ⟨trivial, trivial, a28080, trivial⟩

theorem a28082 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0702.g28082 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28083 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0702.g28083 ⟨trivial, trivial, trivial⟩

theorem a28084 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0702.g28084 ⟨trivial, a28083, trivial, trivial⟩

theorem a28085 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0702.g28085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28086 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0702.g28086 ⟨trivial, a28085, trivial⟩

theorem a28087 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0702.g28087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28088 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 14 Block0702.g28088 ⟨a28087, a28086, a28084, a28082, a28081, trivial, trivial, trivial, a28079, trivial⟩

theorem a28089 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0702.g28089 ⟨a28088, trivial, a28075, trivial, trivial⟩

theorem a28090 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0702.g28090 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28091 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0702.g28091 ⟨trivial, a28090, trivial⟩

theorem a28092 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0702.g28092 ⟨a28091, a28089, trivial⟩

theorem a28093 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0702.g28093 ⟨trivial, trivial, trivial, trivial⟩

theorem a28094 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0702.g28094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28095 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 13 Block0702.g28095 ⟨a28094, trivial, trivial, a28093, trivial, trivial⟩

theorem a28096 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0702.g28096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28097 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0702.g28097 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28098 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0702.g28098 ⟨trivial, trivial, a28097, trivial⟩

theorem a28099 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0702.g28099 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28100 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0702.g28100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28101 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0702.g28101 ⟨trivial, a28100, trivial⟩

theorem a28102 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0702.g28102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28103 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0702.g28103 ⟨a28102, a28101, trivial, a28099, trivial, trivial⟩

theorem a28104 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0702.g28104 ⟨trivial, a28103, trivial⟩

theorem a28105 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0702.g28105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28106 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0702.g28106 ⟨a28105, a28104, a28098, trivial, a28096, trivial, trivial, trivial, a28095, trivial⟩

theorem a28107 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0702.g28107 ⟨a28106, a28092, a28069, a28063, trivial, trivial⟩

theorem a28108 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0702.g28108 ⟨trivial, trivial, trivial, trivial⟩

theorem a28109 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0702.g28109 ⟨a28108, trivial, trivial⟩

theorem a28110 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0702.g28110 ⟨trivial, trivial, trivial, trivial⟩

theorem a28111 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0702.g28111 ⟨trivial, trivial, a28110, trivial⟩

theorem a28112 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0702.g28112 ⟨trivial, trivial, trivial, trivial⟩

theorem a28113 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0702.g28113 ⟨trivial, a28112, trivial⟩

theorem a28114 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0702.g28114 ⟨trivial, a28113, a28111, trivial⟩

theorem a28115 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0702.g28115 ⟨trivial, trivial, trivial⟩

theorem a28116 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0702.g28116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28117 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0702.g28117 ⟨a28116, trivial, a28115, trivial, trivial⟩

theorem a28118 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0702.g28118 ⟨trivial, trivial, a28117, trivial⟩

theorem a28119 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0702.g28119 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28120 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0703.g28120 ⟨trivial, trivial, trivial, trivial⟩

theorem a28121 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0703.g28121 ⟨trivial, a28120, a28119, trivial⟩

theorem a28122 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0703.g28122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28123 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0703.g28123 ⟨a28122, trivial, trivial, trivial⟩

theorem a28124 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0703.g28124 ⟨trivial, trivial, trivial, trivial⟩

theorem a28125 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0703.g28125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a28124, trivial⟩

theorem a28126 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0703.g28126 ⟨a28125, trivial, trivial, trivial⟩

theorem a28127 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0703.g28127 ⟨trivial, a28126, trivial⟩

theorem a28128 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0703.g28128 ⟨trivial, a28127, a28123, trivial⟩

theorem a28129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0703.g28129 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28130 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0703.g28130 ⟨trivial, a28129, trivial⟩

theorem a28131 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0703.g28131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28132 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0703.g28132 ⟨a28131, trivial, a28130, trivial, trivial⟩

theorem a28133 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0703.g28133 ⟨trivial, trivial, trivial, trivial⟩

theorem a28134 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0703.g28134 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28135 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0703.g28135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28136 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0703.g28136 ⟨trivial, a28135, trivial⟩

theorem a28137 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0703.g28137 ⟨trivial, a28136, a28134, trivial⟩

theorem a28138 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0703.g28138 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28139 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0703.g28139 ⟨trivial, a28138, trivial⟩

theorem a28140 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0703.g28140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28141 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0703.g28141 ⟨a28140, a28139, a28137, trivial, a28133, trivial, trivial, trivial, a28132, trivial⟩

theorem a28142 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0703.g28142 ⟨a28141, trivial, a28128, a28121, trivial, trivial⟩

theorem a28143 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0703.g28143 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28144 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0703.g28144 ⟨trivial, a28143, trivial⟩

theorem a28145 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0703.g28145 ⟨a28144, a28142, trivial⟩

theorem a28146 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0703.g28146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28147 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0703.g28147 ⟨a28146, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28148 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0703.g28148 ⟨trivial, trivial, trivial, trivial⟩

theorem a28149 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0703.g28149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28150 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0703.g28150 ⟨trivial, a28149, trivial⟩

theorem a28151 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0703.g28151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28152 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0703.g28152 ⟨a28151, a28150, trivial, trivial, trivial, trivial, trivial⟩

theorem a28153 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0703.g28153 ⟨trivial, a28152, trivial⟩

theorem a28154 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0703.g28154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28155 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0703.g28155 ⟨a28154, a28153, a28148, trivial, trivial, trivial, trivial, a28147, trivial⟩

theorem a28156 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0703.g28156 ⟨a28155, a28145, a28118, a28114, trivial, trivial⟩

theorem a28157 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0703.g28157 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28158 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0703.g28158 ⟨trivial, a28157, trivial⟩

theorem a28159 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0703.g28159 ⟨trivial, a28158, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
