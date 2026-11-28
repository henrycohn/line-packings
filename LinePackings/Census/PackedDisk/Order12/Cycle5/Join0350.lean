module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1400
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1401
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1402
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1403
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0349

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a56000 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1400.g56000 ⟨trivial, trivial, trivial, trivial⟩

theorem a56001 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56001 ⟨trivial, a56000, trivial⟩

theorem a56002 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1400.g56002 ⟨trivial, a56001, trivial, trivial, trivial⟩

theorem a56003 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1400.g56003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56004 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1400.g56004 ⟨trivial, trivial, a56003, trivial, trivial⟩

theorem a56005 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1400.g56005 ⟨trivial, a56004, trivial, trivial⟩

theorem a56006 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56006 ⟨trivial, a56005, trivial⟩

theorem a56007 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 34 Block1400.g56007 ⟨trivial, a56006, a56002, a55999, trivial, a55998, trivial⟩

theorem a56008 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1400.g56008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56009 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1400.g56009 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56010 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1400.g56010 ⟨trivial, trivial, a56009, trivial⟩

theorem a56011 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1400.g56011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56012 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56012 ⟨trivial, a56011, trivial⟩

theorem a56013 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56013 ⟨trivial, a56012, trivial⟩

theorem a56014 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56014 ⟨trivial, a56013, trivial⟩

theorem a56015 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1400.g56015 ⟨trivial, a56014, trivial, trivial, trivial⟩

theorem a56016 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1400.g56016 ⟨trivial, trivial, trivial, trivial⟩

theorem a56017 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1400.g56017 ⟨trivial, trivial, a56016, trivial, trivial⟩

theorem a56018 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1400.g56018 ⟨trivial, trivial, trivial⟩

theorem a56019 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56019 ⟨trivial, a56018, trivial⟩

theorem a56020 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1400.g56020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56021 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1400.g56021 ⟨a56020, a56019, a56017, trivial, trivial⟩

theorem a56022 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56022 ⟨trivial, a56021, trivial⟩

theorem a56023 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1400.g56023 ⟨trivial, a56022, trivial, trivial, trivial, a56015, trivial⟩

theorem a56024 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56024 ⟨trivial, a56023, trivial⟩

theorem a56025 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1400.g56025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56026 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 30 Block1400.g56026 ⟨a56025, a56024, a56010, a56008, trivial, trivial, trivial, trivial, a56007, trivial⟩

theorem a56027 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block1400.g56027 ⟨a56026, a55996, a55882, a55874, trivial, a55869, trivial⟩

theorem a56028 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1400.g56028 ⟨trivial, trivial, trivial, trivial⟩

theorem a56029 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56029 ⟨trivial, a56028, trivial⟩

theorem a56030 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1400.g56030 ⟨trivial, a56029, trivial, trivial, trivial, trivial⟩

theorem a56031 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1400.g56031 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56032 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56032 ⟨trivial, a56031, trivial⟩

theorem a56033 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1400.g56033 ⟨trivial, a56032, trivial, trivial, trivial, a56030, trivial⟩

theorem a56034 : GoodAt (mkPar 12 5) tab12 [1, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1400.g56034 ⟨a56033, trivial⟩

theorem a56035 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1400.g56035 ⟨a56034, a56027, trivial⟩

theorem a56036 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1400.g56036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56037 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1400.g56037 ⟨trivial, trivial, trivial, trivial⟩

theorem a56038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1400.g56038 ⟨trivial, trivial, trivial, trivial⟩

theorem a56039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1400.g56039 ⟨trivial, a56038, trivial⟩

theorem a56040 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56040 ⟨trivial, a56039, trivial⟩

theorem a56041 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1401.g56041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56042 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56042 ⟨trivial, a56041, trivial⟩

theorem a56043 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56043 ⟨trivial, a56042, trivial⟩

theorem a56044 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1401.g56044 ⟨trivial, a56043, trivial, trivial, trivial⟩

theorem a56045 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56045 ⟨trivial, a56044, trivial⟩

theorem a56046 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56046 ⟨trivial, a56045, trivial⟩

theorem a56047 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56047 ⟨trivial, a56046, trivial⟩

theorem a56048 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1401.g56048 ⟨trivial, a56047, trivial, trivial⟩

theorem a56049 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1401.g56049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56050 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1401.g56050 ⟨a56049, a56048, trivial, a56040, trivial⟩

theorem a56051 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56051 ⟨trivial, a56050, trivial⟩

theorem a56052 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1401.g56052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56053 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1401.g56053 ⟨a56052, a56051, a56037, trivial, trivial, a56036, trivial⟩

theorem a56054 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1401.g56054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56055 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1401.g56055 ⟨trivial, trivial, a56054, trivial⟩

theorem a56056 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1401.g56056 ⟨trivial, trivial, trivial⟩

theorem a56057 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56057 ⟨trivial, a56056, trivial⟩

theorem a56058 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56058 ⟨trivial, a56057, trivial⟩

theorem a56059 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1401.g56059 ⟨trivial, a56058, trivial, trivial⟩

theorem a56060 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1401.g56060 ⟨trivial, a56059, trivial, trivial, trivial⟩

theorem a56061 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1401.g56061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56062 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56062 ⟨trivial, a56061, trivial⟩

theorem a56063 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1401.g56063 ⟨trivial, a56062, trivial, trivial⟩

theorem a56064 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1401.g56064 ⟨trivial, trivial, trivial⟩

theorem a56065 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56065 ⟨trivial, a56064, trivial⟩

theorem a56066 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1401.g56066 ⟨trivial, a56065, trivial, trivial⟩

theorem a56067 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1401.g56067 ⟨trivial, a56066, trivial, trivial, trivial⟩

theorem a56068 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56068 ⟨trivial, a56067, trivial⟩

theorem a56069 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block1401.g56069 ⟨trivial, a56068, a56063, trivial, trivial, a56060, trivial⟩

theorem a56070 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1401.g56070 ⟨trivial, a56069, trivial⟩

theorem a56071 : GoodAt (mkPar 12 5) tab12 [6, 0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1401.g56071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56072 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1401.g56072 ⟨a56071, a56070, a56055, trivial, trivial, trivial, a56053, trivial⟩

theorem a56073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1401.g56073 ⟨trivial, trivial, trivial, trivial⟩

theorem a56074 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1401.g56074 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56075 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block1401.g56075 ⟨a56074, trivial, a56073, trivial, trivial⟩

theorem a56076 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1401.g56076 ⟨trivial, trivial, trivial, trivial⟩

theorem a56077 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1401.g56077 ⟨trivial, trivial, a56076, trivial⟩

theorem a56078 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1401.g56078 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1401.g56079 ⟨trivial, trivial, a56078, trivial⟩

theorem a56080 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56080 ⟨trivial, trivial, trivial, trivial⟩

theorem a56081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1402.g56081 ⟨trivial, a56080, trivial, trivial⟩

theorem a56082 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1402.g56082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56083 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1402.g56083 ⟨a56082, a56081, a56079, trivial⟩

theorem a56084 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56084 ⟨trivial, trivial, trivial, trivial⟩

theorem a56085 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1402.g56085 ⟨trivial, trivial, a56084, trivial⟩

theorem a56086 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1402.g56086 ⟨trivial, trivial, a56085, trivial, trivial⟩

theorem a56087 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56087 ⟨trivial, trivial, trivial, trivial⟩

theorem a56088 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56088 ⟨trivial, trivial, trivial, trivial⟩

theorem a56089 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1402.g56089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56090 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1402.g56090 ⟨a56089, a56088, a56087, trivial⟩

theorem a56091 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1402.g56091 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56092 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1402.g56092 ⟨trivial, trivial, a56091, trivial⟩

theorem a56093 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1402.g56093 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56094 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1402.g56094 ⟨trivial, trivial, a56093, trivial⟩

theorem a56095 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1402.g56095 ⟨trivial, a56094, trivial⟩

theorem a56096 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1402.g56096 ⟨trivial, a56095, trivial, trivial⟩

theorem a56097 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1402.g56097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56098 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1402.g56098 ⟨a56097, a56096, a56092, trivial⟩

theorem a56099 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1402.g56099 ⟨trivial, a56098, trivial⟩

theorem a56100 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1402.g56100 ⟨trivial, a56099, a56090, trivial⟩

theorem a56101 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1402.g56101 ⟨trivial, trivial, trivial⟩

theorem a56102 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1402.g56102 ⟨trivial, a56101, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56103 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1402.g56103 ⟨a56102, a56100, a56086, a56083, trivial⟩

theorem a56104 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1402.g56104 ⟨trivial, a56103, trivial⟩

theorem a56105 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56105 ⟨trivial, trivial, trivial, trivial⟩

theorem a56106 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1402.g56106 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56107 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1402.g56107 ⟨a56106, trivial⟩

theorem a56108 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block1402.g56108 ⟨a56107, trivial, trivial, trivial, trivial, trivial, trivial, a56105, trivial⟩

theorem a56109 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1402.g56109 ⟨a56108, a56104, a56077, trivial, trivial, a56075, trivial⟩

theorem a56110 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1402.g56110 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56111 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1402.g56111 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56112 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1402.g56112 ⟨trivial, trivial, a56111, trivial⟩

theorem a56113 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56113 ⟨trivial, trivial, trivial, trivial⟩

theorem a56114 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56114 ⟨trivial, trivial, trivial, trivial⟩

theorem a56115 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1402.g56115 ⟨trivial, trivial, a56114, trivial⟩

theorem a56116 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1402.g56116 ⟨trivial, trivial, a56115, trivial, trivial⟩

theorem a56117 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56117 ⟨trivial, trivial, trivial, trivial⟩

theorem a56118 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1402.g56118 ⟨trivial, a56117, trivial, trivial⟩

theorem a56119 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1402.g56119 ⟨trivial, trivial, trivial, trivial⟩

theorem a56120 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56120 ⟨trivial, trivial, trivial, trivial⟩

theorem a56121 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56121 ⟨trivial, trivial, trivial, trivial⟩

theorem a56122 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1403.g56122 ⟨trivial, a56121, trivial⟩

theorem a56123 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1403.g56123 ⟨trivial, a56122, a56120, trivial⟩

theorem a56124 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1403.g56124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56125 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1403.g56125 ⟨a56124, a56123, a56119, trivial⟩

theorem a56126 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1403.g56126 ⟨trivial, a56125, trivial⟩

theorem a56127 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1403.g56127 ⟨trivial, a56126, a56118, trivial⟩

theorem a56128 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1403.g56128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56129 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1403.g56129 ⟨a56128, a56127, a56116, a56113, trivial⟩

theorem a56130 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56130 ⟨trivial, trivial, trivial, trivial⟩

theorem a56131 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1403.g56131 ⟨trivial, trivial, a56130, trivial⟩

theorem a56132 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1403.g56132 ⟨trivial, trivial, a56131, trivial, trivial⟩

theorem a56133 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56133 ⟨trivial, trivial, trivial, trivial⟩

theorem a56134 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56134 ⟨trivial, trivial, trivial, trivial⟩

theorem a56135 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1403.g56135 ⟨trivial, a56134, trivial⟩

theorem a56136 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1403.g56136 ⟨trivial, a56135, trivial, trivial⟩

theorem a56137 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56137 ⟨trivial, trivial, trivial, trivial⟩

theorem a56138 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1403.g56138 ⟨a56137, trivial⟩

theorem a56139 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1403.g56139 ⟨trivial, a56138, a56136, a56133, trivial⟩

theorem a56140 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56140 ⟨trivial, trivial, trivial, trivial⟩

theorem a56141 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1403.g56141 ⟨trivial, a56140, trivial⟩

theorem a56142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1403.g56142 ⟨trivial, a56141, trivial, trivial⟩

theorem a56143 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1403.g56143 ⟨trivial, a56142, trivial, trivial⟩

theorem a56144 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56144 ⟨trivial, trivial, trivial, trivial⟩

theorem a56145 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1403.g56145 ⟨trivial, trivial, a56144, trivial⟩

theorem a56146 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1403.g56146 ⟨trivial, a56145, trivial⟩

theorem a56147 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1403.g56147 ⟨trivial, a56146, trivial, trivial⟩

theorem a56148 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56148 ⟨trivial, trivial, trivial, trivial⟩

theorem a56149 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56149 ⟨trivial, trivial, trivial, trivial⟩

theorem a56150 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1403.g56150 ⟨trivial, trivial, trivial⟩

theorem a56151 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1403.g56151 ⟨trivial, a56150, a56149, trivial⟩

theorem a56152 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1403.g56152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56153 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1403.g56153 ⟨a56152, a56151, a56148, trivial⟩

theorem a56154 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1403.g56154 ⟨trivial, a56153, trivial⟩

theorem a56155 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1403.g56155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56156 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1403.g56156 ⟨a56155, a56154, a56147, a56143, trivial⟩

theorem a56157 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1403.g56157 ⟨trivial, a56156, trivial⟩

theorem a56158 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1403.g56158 ⟨trivial, a56157, a56139, trivial⟩

theorem a56159 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1403.g56159 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
