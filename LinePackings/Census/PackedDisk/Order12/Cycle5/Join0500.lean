module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2000
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2001
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2002
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2003
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0499

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a80000 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80000 ⟨trivial, a79999, trivial⟩

theorem a80001 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2000.g80001 ⟨trivial, trivial, trivial, trivial⟩

theorem a80002 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80002 ⟨trivial, a80001, trivial⟩

theorem a80003 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2000.g80003 ⟨trivial, a80002, trivial, trivial, a80000, trivial⟩

theorem a80004 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2000.g80004 ⟨a80003, a79998, trivial⟩

theorem a80005 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2000.g80005 ⟨trivial, trivial, trivial, trivial⟩

theorem a80006 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2000.g80006 ⟨trivial, trivial, trivial, trivial⟩

theorem a80007 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80007 ⟨trivial, a80006, trivial⟩

theorem a80008 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2000.g80008 ⟨trivial, a80007, trivial, trivial, a80005, trivial⟩

theorem a80009 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2000.g80009 ⟨a80008, a80004, trivial⟩

theorem a80010 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80010 ⟨trivial, a80009, trivial⟩

theorem a80011 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2000.g80011 ⟨trivial, trivial, trivial, trivial⟩

theorem a80012 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80012 ⟨trivial, a80011, trivial⟩

theorem a80013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2000.g80013 ⟨trivial, trivial, trivial⟩

theorem a80014 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80014 ⟨trivial, a80013, trivial⟩

theorem a80015 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2000.g80015 ⟨trivial, a80014, a80012, trivial⟩

theorem a80016 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2000.g80016 ⟨trivial, trivial, trivial, a80015, trivial⟩

theorem a80017 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2000.g80017 ⟨trivial, trivial, trivial⟩

theorem a80018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2000.g80018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80019 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80019 ⟨trivial, a80018, trivial⟩

theorem a80020 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2000.g80020 ⟨trivial, trivial, trivial⟩

theorem a80021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80021 ⟨trivial, a80020, trivial⟩

theorem a80022 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2000.g80022 ⟨trivial, a80021, a80019, trivial⟩

theorem a80023 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2000.g80023 ⟨trivial, trivial, a80022, trivial⟩

theorem a80024 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80024 ⟨trivial, a80023, trivial⟩

theorem a80025 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2000.g80025 ⟨trivial, trivial, trivial, trivial⟩

theorem a80026 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2000.g80026 ⟨a80025, trivial⟩

theorem a80027 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block2000.g80027 ⟨a80026, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80028 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block2000.g80028 ⟨a80027, a80024, trivial, trivial, a80017, trivial, trivial, trivial, a80016, trivial⟩

theorem a80029 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2000.g80029 ⟨a80028, a80010, a79992, trivial, trivial, a79988, trivial⟩

theorem a80030 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2000.g80030 ⟨a80029, trivial, trivial⟩

theorem a80031 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80031 ⟨trivial, a80030, trivial⟩

theorem a80032 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2000.g80032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80033 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2000.g80033 ⟨a80032, trivial, trivial⟩

theorem a80034 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80034 ⟨trivial, a80033, trivial⟩

theorem a80035 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80035 ⟨trivial, a80034, trivial⟩

theorem a80036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80036 ⟨trivial, a80035, trivial⟩

theorem a80037 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80037 ⟨trivial, a80036, trivial⟩

theorem a80038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2000.g80038 ⟨trivial, trivial, trivial, trivial⟩

theorem a80039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2000.g80039 ⟨trivial, a80038, trivial⟩

theorem a80040 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80040 ⟨trivial, a80039, trivial⟩

theorem a80041 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2001.g80041 ⟨trivial, trivial, a80040, trivial⟩

theorem a80042 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80042 ⟨trivial, a80041, trivial⟩

theorem a80043 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2001.g80043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80044 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2001.g80044 ⟨a80043, a80042, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80045 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2001.g80045 ⟨a80044, a80037, trivial, trivial⟩

theorem a80046 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2001.g80046 ⟨trivial, trivial, trivial, trivial⟩

theorem a80047 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2001.g80047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80048 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2001.g80048 ⟨a80047, trivial, a80046, trivial⟩

theorem a80049 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80049 ⟨trivial, a80048, trivial⟩

theorem a80050 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2001.g80050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80051 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2001.g80051 ⟨a80050, a80049, trivial, trivial, trivial⟩

theorem a80052 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2001.g80052 ⟨a80051, trivial⟩

theorem a80053 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2001.g80053 ⟨trivial, a80052, trivial, trivial⟩

theorem a80054 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80054 ⟨trivial, a80053, trivial⟩

theorem a80055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2001.g80055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80056 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2001.g80056 ⟨a80055, trivial, trivial⟩

theorem a80057 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80057 ⟨trivial, a80056, trivial⟩

theorem a80058 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80058 ⟨trivial, a80057, trivial⟩

theorem a80059 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2001.g80059 ⟨trivial, trivial, trivial, trivial⟩

theorem a80060 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80060 ⟨trivial, a80059, trivial⟩

theorem a80061 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2001.g80061 ⟨trivial, a80060, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80062 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2001.g80062 ⟨a80061, a80058, trivial, trivial⟩

theorem a80063 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80063 ⟨trivial, a80062, trivial⟩

theorem a80064 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2001.g80064 ⟨trivial, a80063, trivial, trivial⟩

theorem a80065 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2001.g80065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80066 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2001.g80066 ⟨a80065, trivial, trivial, trivial⟩

theorem a80067 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80067 ⟨trivial, a80066, trivial⟩

theorem a80068 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2001.g80068 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80069 ⟨trivial, a80068, trivial⟩

theorem a80070 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2001.g80070 ⟨trivial, trivial, trivial, trivial, a80069, trivial⟩

theorem a80071 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2001.g80071 ⟨a80070, a80067, trivial⟩

theorem a80072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2001.g80072 ⟨trivial, trivial, trivial, trivial⟩

theorem a80073 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2001.g80073 ⟨trivial, trivial, trivial, trivial, a80072, trivial⟩

theorem a80074 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2001.g80074 ⟨a80073, a80071, trivial⟩

theorem a80075 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80075 ⟨trivial, a80074, trivial⟩

theorem a80076 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2001.g80076 ⟨trivial, trivial, trivial⟩

theorem a80077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2001.g80077 ⟨trivial, trivial, a80076, trivial⟩

theorem a80078 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2001.g80078 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2001.g80079 ⟨trivial, a80078, trivial⟩

theorem a80080 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2002.g80080 ⟨trivial, trivial, a80079, trivial⟩

theorem a80081 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2002.g80081 ⟨trivial, trivial, a80080, trivial⟩

theorem a80082 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80082 ⟨trivial, a80081, trivial⟩

theorem a80083 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2002.g80083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80084 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2002.g80084 ⟨a80083, a80082, trivial, trivial, trivial, trivial, a80077, trivial⟩

theorem a80085 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2002.g80085 ⟨a80084, a80075, trivial, trivial⟩

theorem a80086 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80086 ⟨trivial, a80085, trivial⟩

theorem a80087 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2002.g80087 ⟨trivial, trivial, trivial⟩

theorem a80088 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80088 ⟨trivial, a80087, trivial⟩

theorem a80089 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2002.g80089 ⟨trivial, trivial, a80088, trivial⟩

theorem a80090 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80090 ⟨trivial, a80089, trivial⟩

theorem a80091 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2002.g80091 ⟨trivial, a80090, trivial, trivial, trivial⟩

theorem a80092 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2002.g80092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80093 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2002.g80093 ⟨a80092, trivial⟩

theorem a80094 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2002.g80094 ⟨trivial, a80093, trivial, trivial⟩

theorem a80095 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2002.g80095 ⟨trivial, trivial, trivial⟩

theorem a80096 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80096 ⟨trivial, a80095, trivial⟩

theorem a80097 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2002.g80097 ⟨trivial, trivial, a80096, trivial⟩

theorem a80098 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80098 ⟨trivial, a80097, trivial⟩

theorem a80099 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2002.g80099 ⟨trivial, a80098, trivial, trivial, trivial⟩

theorem a80100 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80100 ⟨trivial, a80099, trivial⟩

theorem a80101 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 174 Block2002.g80101 ⟨trivial, a80100, trivial, a80094, trivial, trivial, trivial, a80091, trivial⟩

theorem a80102 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2002.g80102 ⟨a80101, a80086, trivial, a80064, a80054, trivial, trivial, a80045, trivial⟩

theorem a80103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2002.g80103 ⟨a80102, a80031, a79977, trivial, trivial, a79964, trivial⟩

theorem a80104 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2002.g80104 ⟨a80103, trivial, trivial⟩

theorem a80105 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2002.g80105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80106 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2002.g80106 ⟨a80105, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2002.g80107 ⟨a80106, trivial, trivial, trivial⟩

theorem a80108 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2002.g80108 ⟨trivial, trivial, trivial⟩

theorem a80109 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2002.g80109 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80110 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2002.g80110 ⟨a80109, trivial, trivial⟩

theorem a80111 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2002.g80111 ⟨trivial, trivial, a80110, trivial⟩

theorem a80112 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2002.g80112 ⟨trivial, trivial, trivial, trivial⟩

theorem a80113 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80113 ⟨trivial, a80112, trivial⟩

theorem a80114 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2002.g80114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80115 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2002.g80115 ⟨a80114, trivial, trivial⟩

theorem a80116 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80116 ⟨trivial, a80115, trivial⟩

theorem a80117 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2002.g80117 ⟨trivial, a80116, trivial⟩

theorem a80118 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2002.g80118 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80119 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2002.g80119 ⟨trivial, trivial, trivial, trivial⟩

theorem a80120 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80120 ⟨trivial, a80119, trivial⟩

theorem a80121 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2003.g80121 ⟨trivial, a80120, trivial, trivial, trivial, trivial, trivial, trivial, a80118, trivial⟩

theorem a80122 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2003.g80122 ⟨a80121, a80117, a80113, trivial, trivial, a80111, trivial⟩

theorem a80123 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2003.g80123 ⟨a80122, trivial, trivial⟩

theorem a80124 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80124 ⟨trivial, a80123, trivial⟩

theorem a80125 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2003.g80125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80126 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2003.g80126 ⟨a80125, trivial, trivial, trivial, trivial⟩

theorem a80127 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2003.g80127 ⟨trivial, trivial, trivial⟩

theorem a80128 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80128 ⟨trivial, a80127, trivial⟩

theorem a80129 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 7, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2003.g80129 ⟨trivial, trivial, trivial⟩

theorem a80130 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2003.g80130 ⟨trivial, a80129, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80131 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2003.g80131 ⟨a80130, a80128, trivial, trivial⟩

theorem a80132 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80132 ⟨trivial, a80131, trivial⟩

theorem a80133 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2003.g80133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80134 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2003.g80134 ⟨a80133, a80132, trivial, trivial, trivial, trivial, trivial, trivial, a80126, trivial⟩

theorem a80135 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2003.g80135 ⟨a80134, a80124, a80108, trivial, trivial, a80107, trivial⟩

theorem a80136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2003.g80136 ⟨a80135, trivial, trivial⟩

theorem a80137 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2003.g80137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80138 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2003.g80138 ⟨a80137, trivial, trivial⟩

theorem a80139 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80139 ⟨trivial, a80138, trivial⟩

theorem a80140 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2003.g80140 ⟨a80139, a80136, trivial⟩

theorem a80141 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2003.g80141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2003.g80142 ⟨a80141, trivial, trivial⟩

theorem a80143 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80143 ⟨trivial, a80142, trivial⟩

theorem a80144 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80144 ⟨trivial, a80143, trivial⟩

theorem a80145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2003.g80145 ⟨trivial, trivial, a80144, trivial⟩

theorem a80146 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2003.g80146 ⟨trivial, trivial, trivial, trivial⟩

theorem a80147 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80147 ⟨trivial, a80146, trivial⟩

theorem a80148 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2003.g80148 ⟨trivial, trivial, trivial⟩

theorem a80149 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80149 ⟨trivial, a80148, trivial⟩

theorem a80150 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80150 ⟨trivial, a80149, trivial⟩

theorem a80151 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2003.g80151 ⟨trivial, trivial, trivial, trivial⟩

theorem a80152 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80152 ⟨trivial, a80151, trivial⟩

theorem a80153 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2003.g80153 ⟨trivial, trivial, a80152, trivial⟩

theorem a80154 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2003.g80154 ⟨trivial, trivial, trivial, a80153, trivial⟩

theorem a80155 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2003.g80155 ⟨trivial, trivial, trivial, trivial⟩

theorem a80156 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2003.g80156 ⟨trivial, a80155, trivial⟩

theorem a80157 : GoodAt (mkPar 12 5) tab12 [9, 5, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2003.g80157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80158 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 254 Block2003.g80158 ⟨a80157, a80156, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a80154, trivial⟩

theorem a80159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2003.g80159 ⟨a80158, a80150, a80147, trivial, trivial, a80145, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
