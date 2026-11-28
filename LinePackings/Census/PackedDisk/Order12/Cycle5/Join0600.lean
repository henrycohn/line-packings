module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2400
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2401
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2402
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2403
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0595
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0598
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0599

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a96000 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2400.g96000 ⟨a95999, a95998, a95995, trivial⟩

theorem a96001 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96001 ⟨trivial, a96000, trivial⟩

theorem a96002 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2400.g96002 ⟨a96001, a95993, trivial⟩

theorem a96003 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2400.g96003 ⟨trivial, trivial, trivial, trivial⟩

theorem a96004 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96004 ⟨trivial, a96003, trivial⟩

theorem a96005 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2400.g96005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96006 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2400.g96006 ⟨trivial, trivial, trivial⟩

theorem a96007 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96007 ⟨trivial, a96006, trivial⟩

theorem a96008 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2400.g96008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96009 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2400.g96009 ⟨a96008, a96007, a96005, trivial, trivial, a96004, trivial⟩

theorem a96010 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2400.g96010 ⟨a96009, trivial, trivial⟩

theorem a96011 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2400.g96011 ⟨trivial, trivial, trivial, trivial⟩

theorem a96012 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2400.g96012 ⟨trivial, trivial, trivial⟩

theorem a96013 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2400.g96013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96014 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block2400.g96014 ⟨a96013, a96012, a96011, trivial, trivial, trivial, trivial⟩

theorem a96015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2400.g96015 ⟨a96014, trivial, trivial⟩

theorem a96016 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96016 ⟨trivial, a96015, trivial⟩

theorem a96017 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2400.g96017 ⟨trivial, trivial, trivial, trivial⟩

theorem a96018 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2400.g96018 ⟨trivial, trivial, trivial, trivial⟩

theorem a96019 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96019 ⟨trivial, a96018, trivial⟩

theorem a96020 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2400.g96020 ⟨trivial, a96019, trivial, trivial, trivial, trivial, a96017, trivial⟩

theorem a96021 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2400.g96021 ⟨a96020, a96016, a96010, trivial⟩

theorem a96022 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2400.g96022 ⟨trivial, trivial, trivial, trivial⟩

theorem a96023 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96023 ⟨trivial, a96022, trivial⟩

theorem a96024 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2400.g96024 ⟨trivial, trivial, a96023, trivial⟩

theorem a96025 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2400.g96025 ⟨trivial, trivial, trivial, trivial⟩

theorem a96026 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96026 ⟨trivial, a96025, trivial⟩

theorem a96027 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96027 ⟨trivial, a96026, trivial⟩

theorem a96028 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2400.g96028 ⟨trivial, a96027, a96024, trivial, trivial⟩

theorem a96029 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2400.g96029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96030 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2400.g96030 ⟨a96029, trivial, trivial⟩

theorem a96031 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96031 ⟨trivial, a96030, trivial⟩

theorem a96032 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96032 ⟨trivial, a96031, trivial⟩

theorem a96033 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2400.g96033 ⟨trivial, a96032, trivial, trivial⟩

theorem a96034 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2400.g96034 ⟨trivial, trivial, trivial, trivial⟩

theorem a96035 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2400.g96035 ⟨trivial, a96034, trivial⟩

theorem a96036 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2400.g96036 ⟨trivial, a96035, a96033, trivial⟩

theorem a96037 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2400.g96037 ⟨trivial, trivial, trivial, trivial⟩

theorem a96038 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2400.g96038 ⟨a96037, trivial⟩

theorem a96039 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2400.g96039 ⟨a96038, trivial⟩

theorem a96040 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2401.g96040 ⟨trivial, trivial, trivial, trivial⟩

theorem a96041 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2401.g96041 ⟨trivial, trivial, trivial, trivial⟩

theorem a96042 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2401.g96042 ⟨a96041, trivial⟩

theorem a96043 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2401.g96043 ⟨trivial, a96042, a96040, trivial⟩

theorem a96044 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2401.g96044 ⟨a96043, a96039, a96036, trivial⟩

theorem a96045 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2401.g96045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96046 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2401.g96046 ⟨trivial, trivial, a96045, trivial⟩

theorem a96047 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2401.g96047 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96048 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2401.g96048 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96049 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2401.g96049 ⟨trivial, a96048, trivial⟩

theorem a96050 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2401.g96050 ⟨trivial, a96049, trivial⟩

theorem a96051 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2401.g96051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96052 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2401.g96052 ⟨a96051, a96050, trivial, trivial, trivial, trivial, a96047, trivial⟩

theorem a96053 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2401.g96053 ⟨a96052, a96046, trivial, trivial⟩

theorem a96054 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2401.g96054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96055 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2401.g96055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96056 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2401.g96056 ⟨a96055, trivial, trivial, trivial, trivial, a96054, trivial⟩

theorem a96057 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2401.g96057 ⟨a96056, a96053, trivial⟩

theorem a96058 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2401.g96058 ⟨trivial, a96057, trivial⟩

theorem a96059 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2401.g96059 ⟨trivial, trivial, trivial, trivial⟩

theorem a96060 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2401.g96060 ⟨trivial, a96059, trivial⟩

theorem a96061 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2401.g96061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96062 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2401.g96062 ⟨trivial, trivial, trivial, trivial⟩

theorem a96063 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2401.g96063 ⟨trivial, trivial, a96062, trivial⟩

theorem a96064 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2401.g96064 ⟨trivial, a96063, trivial⟩

theorem a96065 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2401.g96065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96066 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2401.g96066 ⟨a96065, a96064, trivial, a96061, trivial, trivial, a96060, trivial⟩

theorem a96067 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2401.g96067 ⟨a96066, a96058, trivial, trivial⟩

theorem a96068 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2401.g96068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2401.g96069 ⟨a96068, trivial, trivial⟩

theorem a96070 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2401.g96070 ⟨trivial, trivial, a96069, trivial⟩

theorem a96071 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2401.g96071 ⟨trivial, trivial, trivial⟩

theorem a96072 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2401.g96072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96073 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2401.g96073 ⟨trivial, trivial, trivial⟩

theorem a96074 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2401.g96074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96075 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2401.g96075 ⟨a96074, a96073, trivial, trivial, trivial, trivial, a96072, trivial⟩

theorem a96076 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2401.g96076 ⟨a96075, a96071, trivial, trivial⟩

theorem a96077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2401.g96077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96078 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2401.g96078 ⟨trivial, trivial, trivial, trivial, trivial, a96077, trivial⟩

theorem a96079 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2401.g96079 ⟨a96078, a96076, trivial⟩

theorem a96080 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96080 ⟨trivial, a96079, trivial⟩

theorem a96081 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2402.g96081 ⟨trivial, trivial, trivial, trivial⟩

theorem a96082 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2402.g96082 ⟨trivial, trivial, a96081, trivial⟩

theorem a96083 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2402.g96083 ⟨trivial, trivial, trivial, trivial⟩

theorem a96084 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2402.g96084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96085 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96085 ⟨trivial, a96084, trivial⟩

theorem a96086 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96086 ⟨trivial, a96085, trivial⟩

theorem a96087 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2402.g96087 ⟨trivial, a96086, trivial, trivial⟩

theorem a96088 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2402.g96088 ⟨trivial, trivial, trivial, trivial⟩

theorem a96089 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2402.g96089 ⟨trivial, trivial, a96088, trivial⟩

theorem a96090 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96090 ⟨trivial, a96089, trivial⟩

theorem a96091 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2402.g96091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96092 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2402.g96092 ⟨a96091, a96090, a96087, a96083, trivial, trivial, a96082, trivial⟩

theorem a96093 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2402.g96093 ⟨a96092, a96080, trivial, trivial⟩

theorem a96094 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96094 ⟨trivial, a96093, trivial⟩

theorem a96095 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2402.g96095 ⟨trivial, trivial, trivial, trivial⟩

theorem a96096 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96096 ⟨trivial, a96095, trivial⟩

theorem a96097 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96097 ⟨trivial, a96096, trivial⟩

theorem a96098 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2402.g96098 ⟨trivial, a96097, trivial, trivial, trivial⟩

theorem a96099 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2402.g96099 ⟨trivial, trivial, trivial, trivial⟩

theorem a96100 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2402.g96100 ⟨trivial, trivial, a96099, trivial⟩

theorem a96101 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96101 ⟨trivial, a96100, trivial⟩

theorem a96102 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2402.g96102 ⟨trivial, a96101, trivial, trivial, trivial⟩

theorem a96103 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96103 ⟨trivial, a96102, trivial⟩

theorem a96104 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2402.g96104 ⟨trivial, a96103, trivial, trivial, trivial, trivial, a96098, trivial⟩

theorem a96105 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2402.g96105 ⟨a96104, a96094, a96070, a96067, trivial⟩

theorem a96106 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2402.g96106 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96107 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96107 ⟨trivial, a96106, trivial⟩

theorem a96108 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2402.g96108 ⟨a96107, a96105, trivial⟩

theorem a96109 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2402.g96109 ⟨trivial, trivial, trivial, trivial⟩

theorem a96110 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96110 ⟨trivial, a96109, trivial⟩

theorem a96111 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96111 ⟨trivial, a96110, trivial⟩

theorem a96112 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2402.g96112 ⟨trivial, a96111, trivial, trivial⟩

theorem a96113 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2402.g96113 ⟨trivial, trivial, trivial, trivial⟩

theorem a96114 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96114 ⟨trivial, a96113, trivial⟩

theorem a96115 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2402.g96115 ⟨trivial, a96114, trivial, a96112, trivial⟩

theorem a96116 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2402.g96116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96117 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2402.g96117 ⟨trivial, a96116, trivial⟩

theorem a96118 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2402.g96118 ⟨trivial, a96117, trivial, trivial⟩

theorem a96119 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2402.g96119 ⟨a96118, trivial⟩

theorem a96120 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2403.g96120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96121 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96121 ⟨trivial, a96120, trivial⟩

theorem a96122 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2403.g96122 ⟨trivial, a96121, trivial, trivial⟩

theorem a96123 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2403.g96123 ⟨a96122, trivial⟩

theorem a96124 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2403.g96124 ⟨trivial, a96123, a96119, trivial, trivial⟩

theorem a96125 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2403.g96125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96126 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2403.g96126 ⟨trivial, trivial, a96125, trivial⟩

theorem a96127 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2403.g96127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96128 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2403.g96128 ⟨a96127, trivial, trivial, trivial⟩

theorem a96129 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96129 ⟨trivial, a96128, trivial⟩

theorem a96130 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96130 ⟨trivial, a96129, trivial⟩

theorem a96131 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2403.g96131 ⟨trivial, a96130, trivial, trivial, trivial⟩

theorem a96132 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2403.g96132 ⟨trivial, trivial, trivial, trivial⟩

theorem a96133 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2403.g96133 ⟨trivial, trivial, trivial, trivial⟩

theorem a96134 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96134 ⟨trivial, a96133, trivial⟩

theorem a96135 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96135 ⟨trivial, a96134, trivial⟩

theorem a96136 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2403.g96136 ⟨trivial, a96135, a96132, trivial, trivial⟩

theorem a96137 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96137 ⟨trivial, a96136, trivial⟩

theorem a96138 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2403.g96138 ⟨trivial, a96137, trivial, trivial, a96131, trivial⟩

theorem a96139 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96139 ⟨trivial, a96138, trivial⟩

theorem a96140 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2403.g96140 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96141 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2403.g96141 ⟨a96140, trivial⟩

theorem a96142 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2403.g96142 ⟨a96141, trivial, trivial, trivial, trivial, trivial⟩

theorem a96143 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2403.g96143 ⟨a96142, trivial⟩

theorem a96144 : GoodAt (mkPar 12 5) tab12 [7, 6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2403.g96144 ⟨a96143, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96145 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2403.g96145 ⟨a96144, a96139, a96126, a96124, trivial, trivial, trivial, a96115, trivial⟩

theorem a96146 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2403.g96146 ⟨a96145, a96108, a96044, a96028, trivial, trivial, a96021, trivial⟩

theorem a96147 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2403.g96147 ⟨a96146, a96002, a95831, trivial, trivial, a95810, trivial⟩

theorem a96148 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2403.g96148 ⟨a96147, a95705, a95258, trivial⟩

theorem a96149 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2403.g96149 ⟨trivial, trivial, trivial, trivial⟩

theorem a96150 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2403.g96150 ⟨trivial, trivial, trivial, trivial⟩

theorem a96151 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96151 ⟨trivial, a96150, trivial⟩

theorem a96152 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2403.g96152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96153 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2403.g96153 ⟨a96152, a96151, a96149, trivial⟩

theorem a96154 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2403.g96154 ⟨a96153, trivial⟩

theorem a96155 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2403.g96155 ⟨trivial, a96154, trivial⟩

theorem a96156 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2403.g96156 ⟨trivial, trivial, trivial⟩

theorem a96157 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2403.g96157 ⟨a96156, trivial⟩

theorem a96158 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2403.g96158 ⟨trivial, trivial, trivial, trivial⟩

theorem a96159 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2403.g96159 ⟨a96158, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
