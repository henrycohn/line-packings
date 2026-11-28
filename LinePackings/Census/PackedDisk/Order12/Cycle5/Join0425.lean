module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1700
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1701
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1702
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1703
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0424

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a68000 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68000 ⟨trivial, a67999, trivial⟩

theorem a68001 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1700.g68001 ⟨trivial, a68000, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1700.g68002 ⟨a68001, a67998, trivial, trivial, a67991, trivial⟩

theorem a68003 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1700.g68003 ⟨a68002, a67987, trivial⟩

theorem a68004 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1700.g68004 ⟨trivial, trivial, trivial⟩

theorem a68005 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1700.g68005 ⟨trivial, trivial, trivial⟩

theorem a68006 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68006 ⟨trivial, a68005, trivial⟩

theorem a68007 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68007 ⟨trivial, a68006, trivial⟩

theorem a68008 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68008 ⟨trivial, a68007, trivial⟩

theorem a68009 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1700.g68009 ⟨trivial, trivial, trivial⟩

theorem a68010 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68010 ⟨trivial, a68009, trivial⟩

theorem a68011 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1700.g68011 ⟨trivial, trivial, trivial⟩

theorem a68012 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1700.g68012 ⟨trivial, trivial, a68011, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68013 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1700.g68013 ⟨a68012, a68010, a68008, trivial, trivial, trivial, a68004, trivial⟩

theorem a68014 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1700.g68014 ⟨a68013, trivial, trivial⟩

theorem a68015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1700.g68015 ⟨trivial, trivial, trivial, trivial⟩

theorem a68016 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1700.g68016 ⟨trivial, trivial, trivial, trivial⟩

theorem a68017 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68017 ⟨trivial, a68016, trivial⟩

theorem a68018 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1700.g68018 ⟨trivial, a68017, trivial, trivial, a68015, trivial⟩

theorem a68019 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1700.g68019 ⟨a68018, a68014, trivial⟩

theorem a68020 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68020 ⟨trivial, a68019, trivial⟩

theorem a68021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1700.g68021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68022 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1700.g68022 ⟨a68021, trivial, trivial⟩

theorem a68023 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1700.g68023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68024 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1700.g68024 ⟨a68023, trivial, trivial⟩

theorem a68025 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68025 ⟨trivial, a68024, trivial⟩

theorem a68026 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1700.g68026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68027 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1700.g68027 ⟨a68026, a68025, a68022, trivial⟩

theorem a68028 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1700.g68028 ⟨trivial, trivial, trivial⟩

theorem a68029 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68029 ⟨trivial, a68028, trivial⟩

theorem a68030 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68030 ⟨trivial, a68029, trivial⟩

theorem a68031 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1700.g68031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68032 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1700.g68032 ⟨a68031, a68030, trivial, trivial⟩

theorem a68033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1700.g68033 ⟨trivial, trivial, trivial⟩

theorem a68034 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68034 ⟨trivial, a68033, trivial⟩

theorem a68035 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1700.g68035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1700.g68036 ⟨a68035, a68034, trivial, trivial⟩

theorem a68037 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1700.g68037 ⟨trivial, a68036, trivial⟩

theorem a68038 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1700.g68038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68039 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1700.g68039 ⟨a68038, a68037, a68032, trivial⟩

theorem a68040 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68040 ⟨trivial, a68039, trivial⟩

theorem a68041 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1701.g68041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68042 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1701.g68042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68043 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68043 ⟨trivial, a68042, trivial⟩

theorem a68044 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1701.g68044 ⟨trivial, a68043, trivial, trivial, trivial, trivial, trivial, a68041, trivial⟩

theorem a68045 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1701.g68045 ⟨a68044, a68040, trivial, trivial, trivial, a68027, trivial⟩

theorem a68046 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1701.g68046 ⟨a68045, a68020, a68003, trivial⟩

theorem a68047 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1701.g68047 ⟨trivial, trivial, trivial, trivial⟩

theorem a68048 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68048 ⟨trivial, a68047, trivial⟩

theorem a68049 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1701.g68049 ⟨a68048, a68046, trivial⟩

theorem a68050 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1701.g68050 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68051 ⟨trivial, a68050, trivial⟩

theorem a68052 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68052 ⟨trivial, a68051, trivial⟩

theorem a68053 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68053 ⟨trivial, a68052, trivial⟩

theorem a68054 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68054 ⟨trivial, a68053, trivial⟩

theorem a68055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1701.g68055 ⟨trivial, a68054, trivial, trivial, trivial, trivial⟩

theorem a68056 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1701.g68056 ⟨a68055, trivial, trivial⟩

theorem a68057 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1701.g68057 ⟨trivial, trivial, trivial, trivial⟩

theorem a68058 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1701.g68058 ⟨trivial, trivial, trivial⟩

theorem a68059 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68059 ⟨trivial, a68058, trivial⟩

theorem a68060 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1701.g68060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68061 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1701.g68061 ⟨a68060, a68059, trivial, trivial, trivial, trivial, a68057, trivial⟩

theorem a68062 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1701.g68062 ⟨a68061, trivial, trivial⟩

theorem a68063 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68063 ⟨trivial, a68062, trivial⟩

theorem a68064 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1701.g68064 ⟨trivial, trivial, trivial, trivial⟩

theorem a68065 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68065 ⟨trivial, a68064, trivial⟩

theorem a68066 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1701.g68066 ⟨trivial, a68065, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68067 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1701.g68067 ⟨a68066, a68063, trivial, a68056, trivial⟩

theorem a68068 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1701.g68068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68069 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1701.g68069 ⟨a68068, trivial, trivial⟩

theorem a68070 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1701.g68070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68071 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1701.g68071 ⟨a68070, trivial, trivial⟩

theorem a68072 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68072 ⟨trivial, a68071, trivial⟩

theorem a68073 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1701.g68073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68074 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1701.g68074 ⟨a68073, a68072, trivial, a68069, trivial⟩

theorem a68075 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68075 ⟨trivial, a68074, trivial⟩

theorem a68076 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1701.g68076 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68077 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1701.g68077 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68078 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1701.g68078 ⟨trivial, a68077, trivial⟩

theorem a68079 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1701.g68079 ⟨trivial, a68078, trivial, trivial, trivial, trivial, trivial, a68076, trivial⟩

theorem a68080 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1702.g68080 ⟨a68079, a68075, trivial, trivial, a68067, trivial⟩

theorem a68081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1702.g68081 ⟨trivial, trivial, trivial, trivial⟩

theorem a68082 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1702.g68082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1702.g68083 ⟨a68082, trivial, a68081, trivial, trivial⟩

theorem a68084 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1702.g68084 ⟨trivial, trivial, trivial, trivial⟩

theorem a68085 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1702.g68085 ⟨trivial, trivial, a68084, trivial⟩

theorem a68086 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1702.g68086 ⟨trivial, trivial, trivial, trivial⟩

theorem a68087 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1702.g68087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68088 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1702.g68088 ⟨a68087, trivial, trivial⟩

theorem a68089 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1702.g68089 ⟨trivial, trivial, trivial⟩

theorem a68090 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1702.g68090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68091 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1702.g68091 ⟨a68090, a68089, trivial⟩

theorem a68092 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68092 ⟨trivial, a68091, trivial⟩

theorem a68093 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1702.g68093 ⟨trivial, a68092, a68088, trivial⟩

theorem a68094 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1702.g68094 ⟨trivial, trivial, trivial, trivial⟩

theorem a68095 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1702.g68095 ⟨trivial, trivial, a68094, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68096 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1702.g68096 ⟨a68095, a68093, a68086, trivial, trivial⟩

theorem a68097 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68097 ⟨trivial, a68096, trivial⟩

theorem a68098 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1702.g68098 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68099 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1702.g68099 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68100 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68100 ⟨trivial, a68099, trivial⟩

theorem a68101 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1702.g68101 ⟨trivial, a68100, trivial, trivial, trivial, trivial, a68098, trivial⟩

theorem a68102 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1702.g68102 ⟨a68101, a68097, a68085, a68083, trivial⟩

theorem a68103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1702.g68103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68104 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1702.g68104 ⟨a68103, trivial, trivial⟩

theorem a68105 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68105 ⟨trivial, a68104, trivial⟩

theorem a68106 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68106 ⟨trivial, a68105, trivial⟩

theorem a68107 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1702.g68107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68108 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1702.g68108 ⟨a68107, a68106, trivial, trivial, trivial⟩

theorem a68109 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1702.g68109 ⟨trivial, trivial, trivial⟩

theorem a68110 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68110 ⟨trivial, a68109, trivial⟩

theorem a68111 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1702.g68111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68112 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1702.g68112 ⟨a68111, a68110, trivial, trivial, trivial⟩

theorem a68113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68113 ⟨trivial, a68112, trivial⟩

theorem a68114 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68114 ⟨trivial, a68113, trivial⟩

theorem a68115 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1702.g68115 ⟨trivial, trivial, trivial⟩

theorem a68116 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1702.g68116 ⟨trivial, trivial, trivial⟩

theorem a68117 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1702.g68117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68118 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1702.g68118 ⟨a68117, trivial, trivial⟩

theorem a68119 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1702.g68119 ⟨trivial, a68118, trivial⟩

theorem a68120 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1703.g68120 ⟨trivial, a68119, a68116, trivial⟩

theorem a68121 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1703.g68121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68122 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1703.g68122 ⟨a68121, a68120, a68115, trivial, trivial⟩

theorem a68123 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68123 ⟨trivial, a68122, trivial⟩

theorem a68124 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1703.g68124 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68125 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1703.g68125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a68124, trivial⟩

theorem a68126 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1703.g68126 ⟨a68125, a68123, a68114, a68108, trivial⟩

theorem a68127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68127 ⟨trivial, a68126, trivial⟩

theorem a68128 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1703.g68128 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68129 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68129 ⟨trivial, a68128, trivial⟩

theorem a68130 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1703.g68130 ⟨trivial, a68129, trivial, trivial, trivial, trivial⟩

theorem a68131 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1703.g68131 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68132 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68132 ⟨trivial, a68131, trivial⟩

theorem a68133 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1703.g68133 ⟨trivial, a68132, trivial, trivial, trivial, trivial⟩

theorem a68134 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68134 ⟨trivial, a68133, trivial⟩

theorem a68135 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1703.g68135 ⟨trivial, a68134, trivial, trivial, trivial, a68130, trivial⟩

theorem a68136 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1703.g68136 ⟨a68135, a68127, a68102, trivial⟩

theorem a68137 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1703.g68137 ⟨trivial, trivial, trivial, trivial⟩

theorem a68138 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1703.g68138 ⟨a68137, trivial⟩

theorem a68139 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1703.g68139 ⟨a68138, a68136, trivial⟩

theorem a68140 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1703.g68140 ⟨trivial, trivial, trivial, trivial⟩

theorem a68141 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1703.g68141 ⟨trivial, trivial, trivial, trivial⟩

theorem a68142 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1703.g68142 ⟨a68141, trivial⟩

theorem a68143 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1703.g68143 ⟨trivial, a68142, a68140, trivial⟩

theorem a68144 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1703.g68144 ⟨a68143, a68139, trivial⟩

theorem a68145 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1703.g68145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68146 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1703.g68146 ⟨a68145, trivial, trivial, trivial⟩

theorem a68147 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1703.g68147 ⟨trivial, trivial, trivial⟩

theorem a68148 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1703.g68148 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68149 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1703.g68149 ⟨a68148, a68147, trivial⟩

theorem a68150 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68150 ⟨trivial, a68149, trivial⟩

theorem a68151 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68151 ⟨trivial, a68150, trivial⟩

theorem a68152 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1703.g68152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1703.g68153 ⟨a68152, a68151, trivial, trivial⟩

theorem a68154 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68154 ⟨trivial, a68153, trivial⟩

theorem a68155 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1703.g68155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68156 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1703.g68156 ⟨trivial, a68155, trivial⟩

theorem a68157 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1703.g68157 ⟨trivial, a68156, trivial, trivial, trivial, trivial, trivial⟩

theorem a68158 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1703.g68158 ⟨a68157, a68154, a68146, trivial⟩

theorem a68159 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1703.g68159 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
