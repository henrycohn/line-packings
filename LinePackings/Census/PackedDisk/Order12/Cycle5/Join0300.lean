module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1200
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1201
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1202
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1203
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0298
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0299

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a48000 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1200.g48000 ⟨a47999, a47990, trivial, trivial⟩

theorem a48001 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1200.g48001 ⟨trivial, trivial, trivial, trivial⟩

theorem a48002 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1200.g48002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48003 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48003 ⟨trivial, a48002, trivial⟩

theorem a48004 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1200.g48004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48005 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1200.g48005 ⟨a48004, a48003, a48001, trivial, trivial⟩

theorem a48006 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1200.g48006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48007 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48007 ⟨trivial, a48006, trivial⟩

theorem a48008 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1200.g48008 ⟨trivial, a48007, trivial, trivial⟩

theorem a48009 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1200.g48009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48010 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48010 ⟨trivial, a48009, trivial⟩

theorem a48011 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1200.g48011 ⟨trivial, a48010, trivial, trivial, trivial⟩

theorem a48012 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48012 ⟨trivial, a48011, trivial⟩

theorem a48013 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1200.g48013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48014 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1200.g48014 ⟨a48013, a48012, a48008, trivial, trivial, a48005, trivial⟩

theorem a48015 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1200.g48015 ⟨a48014, trivial, a48000, trivial⟩

theorem a48016 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1200.g48016 ⟨trivial, trivial, trivial, trivial⟩

theorem a48017 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48017 ⟨trivial, a48016, trivial⟩

theorem a48018 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1200.g48018 ⟨a48017, a48015, trivial⟩

theorem a48019 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1200.g48019 ⟨trivial, trivial, trivial, trivial⟩

theorem a48020 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1200.g48020 ⟨trivial, trivial, trivial, a48019, trivial⟩

theorem a48021 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1200.g48021 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48022 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48022 ⟨trivial, a48021, trivial⟩

theorem a48023 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1200.g48023 ⟨trivial, a48022, trivial, trivial, trivial⟩

theorem a48024 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1200.g48024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48025 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48025 ⟨trivial, a48024, trivial⟩

theorem a48026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1200.g48026 ⟨trivial, a48025, trivial, trivial, trivial⟩

theorem a48027 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48027 ⟨trivial, a48026, trivial⟩

theorem a48028 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1200.g48028 ⟨trivial, a48027, trivial, a48023, trivial⟩

theorem a48029 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48029 ⟨trivial, a48028, trivial⟩

theorem a48030 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1200.g48030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48031 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1200.g48031 ⟨a48030, a48029, trivial, trivial, trivial, trivial, a48020, trivial⟩

theorem a48032 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1200.g48032 ⟨a48031, a48018, a47983, a47981, trivial⟩

theorem a48033 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1200.g48033 ⟨a48032, trivial⟩

theorem a48034 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1200.g48034 ⟨trivial, trivial, trivial⟩

theorem a48035 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1200.g48035 ⟨trivial, a48034, trivial, trivial⟩

theorem a48036 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1200.g48036 ⟨trivial, a48035, trivial, trivial⟩

theorem a48037 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1200.g48037 ⟨trivial, trivial, a48036, trivial⟩

theorem a48038 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1200.g48038 ⟨trivial, a48037, trivial⟩

theorem a48039 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1200.g48039 ⟨trivial, a48038, trivial, trivial, trivial⟩

theorem a48040 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1201.g48040 ⟨a48039, trivial⟩

theorem a48041 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1201.g48041 ⟨a48040, a48033, a47971, trivial, a47964, trivial⟩

theorem a48042 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1201.g48042 ⟨a48041, a47948, trivial, a47845, trivial⟩

theorem a48043 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1201.g48043 ⟨a48042, trivial, trivial⟩

theorem a48044 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1201.g48044 ⟨a48043, a47813, trivial⟩

theorem a48045 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1201.g48045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48046 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1201.g48046 ⟨trivial, a48045, trivial⟩

theorem a48047 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1201.g48047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48048 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1201.g48048 ⟨a48047, a48046, trivial, trivial, trivial, trivial⟩

theorem a48049 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1201.g48049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48050 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1201.g48050 ⟨trivial, a48049, trivial⟩

theorem a48051 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1201.g48051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48052 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1201.g48052 ⟨a48051, a48050, trivial, trivial, trivial, trivial⟩

theorem a48053 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1201.g48053 ⟨trivial, a48052, trivial⟩

theorem a48054 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1201.g48054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48055 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1201.g48055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48056 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1201.g48056 ⟨trivial, a48055, trivial⟩

theorem a48057 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1201.g48057 ⟨trivial, a48056, trivial, trivial, trivial, trivial, a48054, trivial⟩

theorem a48058 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1201.g48058 ⟨a48057, a48053, trivial, a48048, trivial⟩

theorem a48059 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1201.g48059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48060 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1201.g48060 ⟨trivial, a48059, trivial⟩

theorem a48061 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1201.g48061 ⟨trivial, a48060, trivial, trivial, trivial, trivial⟩

theorem a48062 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1201.g48062 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48063 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1201.g48063 ⟨trivial, a48062, trivial⟩

theorem a48064 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1201.g48064 ⟨trivial, a48063, trivial, trivial, trivial, a48061, trivial⟩

theorem a48065 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1201.g48065 ⟨a48064, trivial, a48058, trivial⟩

theorem a48066 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1201.g48066 ⟨a48065, trivial⟩

theorem a48067 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1201.g48067 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1201.g48068 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48069 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1201.g48069 ⟨trivial, a48068, trivial⟩

theorem a48070 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1201.g48070 ⟨trivial, a48069, trivial, a48067, trivial⟩

theorem a48071 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1201.g48071 ⟨trivial, trivial, a48070, trivial⟩

theorem a48072 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1201.g48072 ⟨a48071, trivial⟩

theorem a48073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1201.g48073 ⟨a48072, a48066, trivial, trivial, trivial⟩

theorem a48074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1201.g48074 ⟨a48073, trivial, trivial⟩

theorem a48075 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1201.g48075 ⟨a48074, trivial⟩

theorem a48076 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1201.g48076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1201.g48077 ⟨trivial, trivial, trivial, a48076, trivial⟩

theorem a48078 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1201.g48078 ⟨trivial, a48077, trivial⟩

theorem a48079 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1201.g48079 ⟨trivial, a48078, trivial, trivial, trivial⟩

theorem a48080 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1202.g48080 ⟨a48079, trivial⟩

theorem a48081 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1202.g48081 ⟨trivial, a48080, trivial, trivial, trivial, trivial, trivial⟩

theorem a48082 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1202.g48082 ⟨a48081, trivial, trivial, trivial, trivial⟩

theorem a48083 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1202.g48083 ⟨a48082, trivial, trivial⟩

theorem a48084 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1202.g48084 ⟨a48083, a48075, trivial⟩

theorem a48085 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1202.g48085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48086 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1202.g48086 ⟨trivial, trivial, a48085, trivial⟩

theorem a48087 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1202.g48087 ⟨trivial, a48086, trivial⟩

theorem a48088 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1202.g48088 ⟨trivial, a48087, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48089 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1202.g48089 ⟨a48088, trivial, trivial, trivial, trivial, trivial⟩

theorem a48090 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1202.g48090 ⟨a48089, trivial, trivial⟩

theorem a48091 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1202.g48091 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48092 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1202.g48092 ⟨a48091, a48090, trivial⟩

theorem a48093 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1202.g48093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48094 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1202.g48094 ⟨a48093, trivial, trivial⟩

theorem a48095 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1202.g48095 ⟨trivial, trivial, a48094, trivial⟩

theorem a48096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1202.g48096 ⟨trivial, trivial, trivial⟩

theorem a48097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1202.g48097 ⟨trivial, a48096, trivial⟩

theorem a48098 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1202.g48098 ⟨trivial, a48097, trivial, trivial⟩

theorem a48099 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1202.g48099 ⟨trivial, a48098, trivial⟩

theorem a48100 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1202.g48100 ⟨trivial, a48099, trivial⟩

theorem a48101 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1202.g48101 ⟨trivial, a48100, trivial, trivial⟩

theorem a48102 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1202.g48102 ⟨trivial, trivial, trivial, trivial⟩

theorem a48103 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1202.g48103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48104 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1202.g48104 ⟨a48103, trivial, a48102, trivial⟩

theorem a48105 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1202.g48105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48106 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1202.g48106 ⟨trivial, trivial, trivial, trivial, trivial, a48105, trivial⟩

theorem a48107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1202.g48107 ⟨a48106, trivial, a48104, trivial⟩

theorem a48108 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1202.g48108 ⟨trivial, a48107, trivial⟩

theorem a48109 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1202.g48109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48110 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1202.g48110 ⟨trivial, a48109, trivial⟩

theorem a48111 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1202.g48111 ⟨trivial, a48110, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48112 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1202.g48112 ⟨a48111, a48108, trivial, trivial⟩

theorem a48113 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1202.g48113 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48114 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1202.g48114 ⟨a48113, a48112, trivial⟩

theorem a48115 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1202.g48115 ⟨trivial, a48114, trivial⟩

theorem a48116 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1202.g48116 ⟨trivial, trivial, trivial, trivial⟩

theorem a48117 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1202.g48117 ⟨trivial, trivial, trivial, a48116, trivial⟩

theorem a48118 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1202.g48118 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48119 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1202.g48119 ⟨trivial, trivial, a48118, trivial⟩

theorem a48120 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1203.g48120 ⟨a48119, trivial⟩

theorem a48121 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1203.g48121 ⟨trivial, a48120, trivial, trivial⟩

theorem a48122 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1203.g48122 ⟨trivial, trivial, trivial, trivial⟩

theorem a48123 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1203.g48123 ⟨trivial, a48122, trivial⟩

theorem a48124 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1203.g48124 ⟨trivial, a48123, trivial, trivial, trivial⟩

theorem a48125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1203.g48125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48126 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1203.g48126 ⟨trivial, a48125, trivial⟩

theorem a48127 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1203.g48127 ⟨trivial, a48126, a48124, trivial⟩

theorem a48128 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1203.g48128 ⟨trivial, a48127, trivial⟩

theorem a48129 : GoodAt (mkPar 12 5) tab12 [7, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1203.g48129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48130 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1203.g48130 ⟨a48129, a48128, trivial, a48121, trivial, trivial, trivial, a48117, trivial⟩

theorem a48131 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1203.g48131 ⟨a48130, a48115, a48101, trivial, trivial, a48095, trivial⟩

theorem a48132 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1203.g48132 ⟨a48131, trivial, trivial, a48092, trivial⟩

theorem a48133 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1203.g48133 ⟨a48132, a48084, trivial⟩

theorem a48134 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1203.g48134 ⟨trivial, trivial, trivial, trivial⟩

theorem a48135 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1203.g48135 ⟨trivial, a48134, trivial⟩

theorem a48136 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1203.g48136 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48137 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1203.g48137 ⟨a48136, a48135, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48138 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1203.g48138 ⟨a48137, trivial, trivial, trivial⟩

theorem a48139 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1203.g48139 ⟨a48138, trivial, trivial⟩

theorem a48140 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1203.g48140 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48141 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1203.g48141 ⟨a48140, a48139, trivial⟩

theorem a48142 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1203.g48142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48143 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1203.g48143 ⟨a48142, trivial, trivial, trivial, trivial, trivial⟩

theorem a48144 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1203.g48144 ⟨a48143, trivial, trivial⟩

theorem a48145 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1203.g48145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48146 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1203.g48146 ⟨a48145, a48144, trivial⟩

theorem a48147 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1203.g48147 ⟨trivial, a48146, trivial⟩

theorem a48148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1203.g48148 ⟨trivial, trivial, trivial, trivial⟩

theorem a48149 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1203.g48149 ⟨trivial, trivial, trivial, trivial⟩

theorem a48150 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1203.g48150 ⟨trivial, a48149, trivial⟩

theorem a48151 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1203.g48151 ⟨trivial, trivial, trivial, trivial⟩

theorem a48152 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1203.g48152 ⟨trivial, trivial, trivial, a48151, trivial⟩

theorem a48153 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1203.g48153 ⟨trivial, a48152, trivial⟩

theorem a48154 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1203.g48154 ⟨trivial, a48153, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48155 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1203.g48155 ⟨a48154, a48150, trivial, trivial, trivial, a48148, trivial⟩

theorem a48156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1203.g48156 ⟨a48155, a48147, a48141, trivial⟩

theorem a48157 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1203.g48157 ⟨trivial, trivial, trivial, trivial⟩

theorem a48158 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1203.g48158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48159 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1203.g48159 ⟨a48158, trivial, a48157, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
