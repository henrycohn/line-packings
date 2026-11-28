module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1500
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1501
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1502
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1503
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0374

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a60000 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1500.g60000 ⟨trivial, trivial, trivial⟩

theorem a60001 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1500.g60001 ⟨trivial, a60000, trivial⟩

theorem a60002 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1500.g60002 ⟨trivial, a60001, trivial, trivial⟩

theorem a60003 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1500.g60003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60004 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1500.g60004 ⟨a60003, trivial, trivial⟩

theorem a60005 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1500.g60005 ⟨trivial, a60004, trivial⟩

theorem a60006 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1500.g60006 ⟨trivial, trivial, a60005, trivial⟩

theorem a60007 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1500.g60007 ⟨trivial, a60006, trivial⟩

theorem a60008 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1500.g60008 ⟨trivial, trivial, trivial, trivial⟩

theorem a60009 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1500.g60009 ⟨trivial, a60008, trivial⟩

theorem a60010 : GoodAt (mkPar 12 5) tab12 [6, 8, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1500.g60010 ⟨trivial, a60009, trivial, trivial⟩

theorem a60011 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 959 Block1500.g60011 ⟨trivial, trivial, trivial, a60010, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60012 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 78 Block1500.g60012 ⟨a60011, a60007, trivial, a60002, a59999, trivial, trivial, trivial, a59994, trivial⟩

theorem a60013 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1500.g60013 ⟨a60012, a59992, trivial, trivial, a59983, trivial⟩

theorem a60014 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1500.g60014 ⟨a60013, trivial, trivial⟩

theorem a60015 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1500.g60015 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60016 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1500.g60016 ⟨a60015, trivial, trivial⟩

theorem a60017 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1500.g60017 ⟨trivial, a60016, trivial⟩

theorem a60018 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1500.g60018 ⟨a60017, a60014, trivial⟩

theorem a60019 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1500.g60019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60020 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1500.g60020 ⟨trivial, trivial, a60019, trivial⟩

theorem a60021 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1500.g60021 ⟨a60020, trivial⟩

theorem a60022 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1500.g60022 ⟨a60021, trivial, trivial, trivial⟩

theorem a60023 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1500.g60023 ⟨a60022, trivial, trivial⟩

theorem a60024 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1500.g60024 ⟨trivial, a60023, trivial⟩

theorem a60025 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1500.g60025 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60026 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1500.g60026 ⟨a60025, trivial, trivial, trivial⟩

theorem a60027 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1500.g60027 ⟨a60026, a60024, trivial⟩

theorem a60028 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1500.g60028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60029 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1500.g60029 ⟨a60028, a60027, trivial⟩

theorem a60030 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1500.g60030 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60031 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1500.g60031 ⟨a60030, a60029, trivial⟩

theorem a60032 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1500.g60032 ⟨trivial, a60031, trivial⟩

theorem a60033 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1500.g60033 ⟨trivial, trivial, trivial, trivial⟩

theorem a60034 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1500.g60034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60035 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1500.g60035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60036 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1500.g60036 ⟨trivial, trivial, a60035, trivial⟩

theorem a60037 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1500.g60037 ⟨a60036, trivial⟩

theorem a60038 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1500.g60038 ⟨trivial, a60037, trivial, trivial, trivial⟩

theorem a60039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1500.g60039 ⟨a60038, trivial, trivial⟩

theorem a60040 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60040 ⟨trivial, a60039, trivial⟩

theorem a60041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60041 ⟨trivial, a60040, trivial⟩

theorem a60042 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60042 ⟨trivial, a60041, trivial⟩

theorem a60043 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1501.g60043 ⟨trivial, trivial, a60042, trivial⟩

theorem a60044 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60044 ⟨trivial, a60043, trivial⟩

theorem a60045 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 11 2047 Block1501.g60045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60046 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block1501.g60046 ⟨a60045, a60044, trivial, a60034, trivial, trivial, a60033, trivial⟩

theorem a60047 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1501.g60047 ⟨a60046, a60032, trivial, trivial⟩

theorem a60048 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1501.g60048 ⟨trivial, trivial, trivial⟩

theorem a60049 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1501.g60049 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60050 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1501.g60050 ⟨a60049, trivial, trivial⟩

theorem a60051 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60051 ⟨trivial, a60050, trivial⟩

theorem a60052 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1501.g60052 ⟨trivial, a60051, trivial, a60048, trivial⟩

theorem a60053 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1501.g60053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60054 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60054 ⟨trivial, a60053, trivial⟩

theorem a60055 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1501.g60055 ⟨a60054, trivial⟩

theorem a60056 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1501.g60056 ⟨a60055, trivial, trivial, trivial⟩

theorem a60057 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1501.g60057 ⟨a60056, trivial, trivial⟩

theorem a60058 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60058 ⟨trivial, a60057, trivial⟩

theorem a60059 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1501.g60059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1501.g60060 ⟨a60059, trivial, trivial, trivial⟩

theorem a60061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1501.g60061 ⟨a60060, a60058, trivial⟩

theorem a60062 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1501.g60062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60063 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1501.g60063 ⟨a60062, a60061, trivial⟩

theorem a60064 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1501.g60064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60065 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1501.g60065 ⟨a60064, trivial, trivial, trivial, trivial, trivial⟩

theorem a60066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1501.g60066 ⟨a60065, a60063, trivial⟩

theorem a60067 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60067 ⟨trivial, a60066, trivial⟩

theorem a60068 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1501.g60068 ⟨trivial, trivial, trivial⟩

theorem a60069 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60069 ⟨trivial, a60068, trivial⟩

theorem a60070 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1501.g60070 ⟨trivial, trivial, a60069, trivial⟩

theorem a60071 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60071 ⟨trivial, a60070, trivial⟩

theorem a60072 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1501.g60072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60073 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1501.g60073 ⟨a60072, a60071, trivial, trivial, trivial, trivial, trivial⟩

theorem a60074 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1501.g60074 ⟨a60073, a60067, trivial, trivial⟩

theorem a60075 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60075 ⟨trivial, a60074, trivial⟩

theorem a60076 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1501.g60076 ⟨trivial, trivial, trivial⟩

theorem a60077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1501.g60077 ⟨trivial, trivial, a60076, trivial⟩

theorem a60078 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1501.g60078 ⟨trivial, a60077, trivial⟩

theorem a60079 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1501.g60079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60080 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1502.g60080 ⟨a60079, a60078, trivial, trivial, trivial⟩

theorem a60081 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1502.g60081 ⟨trivial, trivial, trivial, trivial⟩

theorem a60082 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60082 ⟨trivial, a60081, trivial⟩

theorem a60083 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1502.g60083 ⟨trivial, a60082, trivial, trivial, trivial⟩

theorem a60084 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1502.g60084 ⟨trivial, trivial, trivial⟩

theorem a60085 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60085 ⟨trivial, a60084, trivial⟩

theorem a60086 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1502.g60086 ⟨trivial, trivial, a60085, trivial⟩

theorem a60087 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60087 ⟨trivial, a60086, trivial⟩

theorem a60088 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1502.g60088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60089 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1502.g60089 ⟨a60088, a60087, trivial, trivial, trivial⟩

theorem a60090 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60090 ⟨trivial, a60089, trivial⟩

theorem a60091 : GoodAt (mkPar 12 5) tab12 [4, 8, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1502.g60091 ⟨trivial, trivial, trivial, trivial⟩

theorem a60092 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1502.g60092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60093 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60093 ⟨trivial, a60092, trivial⟩

theorem a60094 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 751 Block1502.g60094 ⟨trivial, a60093, trivial, trivial, trivial, a60091, trivial, trivial, trivial, trivial, trivial⟩

theorem a60095 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 94 Block1502.g60095 ⟨a60094, a60090, trivial, a60083, trivial, trivial, trivial, trivial, a60080, trivial⟩

theorem a60096 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block1502.g60096 ⟨a60095, a60075, trivial, a60052, trivial, trivial, a60047, trivial⟩

theorem a60097 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1502.g60097 ⟨a60096, a60018, a59978, trivial⟩

theorem a60098 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1502.g60098 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60099 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1502.g60099 ⟨trivial, trivial, trivial, trivial, a60098, trivial⟩

theorem a60100 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1502.g60100 ⟨trivial, trivial, a60099, trivial⟩

theorem a60101 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1502.g60101 ⟨a60100, trivial⟩

theorem a60102 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1502.g60102 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60103 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1502.g60103 ⟨trivial, trivial, a60102, trivial⟩

theorem a60104 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1502.g60104 ⟨a60103, trivial⟩

theorem a60105 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1502.g60105 ⟨a60104, a60101, trivial, trivial, trivial⟩

theorem a60106 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1502.g60106 ⟨a60105, trivial, trivial⟩

theorem a60107 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1502.g60107 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60108 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1502.g60108 ⟨a60107, trivial⟩

theorem a60109 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1502.g60109 ⟨trivial, a60108, trivial, trivial, trivial, trivial⟩

theorem a60110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1502.g60110 ⟨a60109, trivial, trivial, trivial⟩

theorem a60111 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1502.g60111 ⟨a60110, a60106, trivial⟩

theorem a60112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60112 ⟨trivial, a60111, trivial⟩

theorem a60113 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1502.g60113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60114 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1502.g60114 ⟨a60113, trivial, trivial, trivial⟩

theorem a60115 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60115 ⟨trivial, a60114, trivial⟩

theorem a60116 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60116 ⟨trivial, a60115, trivial⟩

theorem a60117 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1502.g60117 ⟨trivial, trivial, trivial, trivial⟩

theorem a60118 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60118 ⟨trivial, a60117, trivial⟩

theorem a60119 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1502.g60119 ⟨trivial, a60118, trivial⟩

theorem a60120 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1503.g60120 ⟨trivial, a60119, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60121 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1503.g60121 ⟨a60120, trivial, trivial, a60116, trivial⟩

theorem a60122 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1503.g60122 ⟨a60121, a60112, trivial⟩

theorem a60123 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1503.g60123 ⟨trivial, trivial, trivial, trivial⟩

theorem a60124 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1503.g60124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60125 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1503.g60125 ⟨a60124, trivial, trivial, trivial, a60123, trivial⟩

theorem a60126 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1503.g60126 ⟨a60125, a60122, trivial⟩

theorem a60127 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1503.g60127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60128 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60128 ⟨trivial, a60127, trivial⟩

theorem a60129 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1503.g60129 ⟨a60128, trivial⟩

theorem a60130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1503.g60130 ⟨trivial, a60129, trivial, trivial, trivial⟩

theorem a60131 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1503.g60131 ⟨a60130, trivial, trivial⟩

theorem a60132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60132 ⟨trivial, a60131, trivial⟩

theorem a60133 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1503.g60133 ⟨trivial, trivial, trivial, trivial⟩

theorem a60134 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60134 ⟨trivial, a60133, trivial⟩

theorem a60135 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1503.g60135 ⟨trivial, a60134, trivial, trivial, trivial, trivial, trivial⟩

theorem a60136 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1503.g60136 ⟨a60135, trivial, trivial, trivial⟩

theorem a60137 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1503.g60137 ⟨a60136, a60132, trivial⟩

theorem a60138 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1503.g60138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60139 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1503.g60139 ⟨a60138, trivial, trivial, trivial⟩

theorem a60140 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60140 ⟨trivial, a60139, trivial⟩

theorem a60141 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1503.g60141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60142 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1503.g60142 ⟨a60141, a60140, trivial⟩

theorem a60143 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1503.g60143 ⟨trivial, trivial, trivial⟩

theorem a60144 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60144 ⟨trivial, a60143, trivial⟩

theorem a60145 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60145 ⟨trivial, a60144, trivial⟩

theorem a60146 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1503.g60146 ⟨trivial, trivial, trivial, trivial⟩

theorem a60147 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60147 ⟨trivial, a60146, trivial⟩

theorem a60148 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1503.g60148 ⟨trivial, a60147, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1503.g60149 ⟨a60148, a60145, trivial, trivial, a60142, trivial⟩

theorem a60150 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1503.g60150 ⟨a60149, a60137, trivial⟩

theorem a60151 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1503.g60151 ⟨trivial, trivial, trivial⟩

theorem a60152 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60152 ⟨trivial, a60151, trivial⟩

theorem a60153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1503.g60153 ⟨trivial, a60152, trivial, trivial⟩

theorem a60154 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1503.g60154 ⟨trivial, trivial, trivial⟩

theorem a60155 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60155 ⟨trivial, a60154, trivial⟩

theorem a60156 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1503.g60156 ⟨trivial, a60155, trivial, trivial⟩

theorem a60157 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1503.g60157 ⟨trivial, a60156, trivial⟩

theorem a60158 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1503.g60158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60159 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1503.g60159 ⟨a60158, a60157, trivial, trivial, a60153, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
