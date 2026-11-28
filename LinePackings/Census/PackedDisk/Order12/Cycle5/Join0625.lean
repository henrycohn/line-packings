module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2500
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2501
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2502
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2503
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0617
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0622
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0623
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0624

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a100000 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100000 ⟨trivial, a99999, trivial⟩

theorem a100001 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100001 ⟨trivial, a100000, trivial⟩

theorem a100002 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2500.g100002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100003 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2500.g100003 ⟨a100002, a100001, a99996, trivial, trivial, trivial⟩

theorem a100004 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2500.g100004 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100005 : GoodAt (mkPar 12 5) tab12 [4, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2500.g100005 ⟨trivial, trivial, a100004, trivial⟩

theorem a100006 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2500.g100006 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2500.g100007 ⟨trivial, trivial, trivial, trivial⟩

theorem a100008 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100008 ⟨trivial, a100007, trivial⟩

theorem a100009 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100009 ⟨trivial, a100008, trivial⟩

theorem a100010 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100010 ⟨trivial, a100009, trivial⟩

theorem a100011 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2500.g100011 ⟨trivial, a100010, trivial, trivial⟩

theorem a100012 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2500.g100012 ⟨trivial, trivial, trivial, trivial⟩

theorem a100013 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100013 ⟨trivial, a100012, trivial⟩

theorem a100014 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100014 ⟨trivial, a100013, trivial⟩

theorem a100015 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100015 ⟨trivial, a100014, trivial⟩

theorem a100016 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2500.g100016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100017 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2500.g100017 ⟨a100016, a100015, a100011, a100006, trivial, trivial⟩

theorem a100018 : GoodAt (mkPar 12 5) tab12 [5, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100018 ⟨trivial, a100017, trivial⟩

theorem a100019 : GoodAt (mkPar 12 5) tab12 [6, 0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2500.g100019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100020 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2500.g100020 ⟨a100019, a100018, a100005, trivial, trivial, trivial, a100003, trivial⟩

theorem a100021 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100021 ⟨trivial, a100020, trivial⟩

theorem a100022 : GoodAt (mkPar 12 5) tab12 [0, 10, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2500.g100022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100023 : GoodAt (mkPar 12 5) tab12 [0, 0, 10, 10, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2500.g100023 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100024 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 10, 10, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2500.g100024 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100025 : GoodAt (mkPar 12 5) tab12 [6, 0, 10, 10, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2500.g100025 ⟨a100024, trivial⟩

theorem a100026 : GoodAt (mkPar 12 5) tab12 [0, 10, 10, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2500.g100026 ⟨a100025, trivial, trivial, trivial, trivial, trivial, a100023, trivial⟩

theorem a100027 : GoodAt (mkPar 12 5) tab12 [10, 10, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2500.g100027 ⟨a100026, trivial⟩

theorem a100028 : GoodAt (mkPar 12 5) tab12 [10, 8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 11 1022 Block2500.g100028 ⟨a100027, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a100022, trivial⟩

theorem a100029 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 11 126 Block2500.g100029 ⟨a100028, a100021, a99994, a99989, trivial, trivial, trivial, trivial, trivial, trivial, a99984, trivial⟩

theorem a100030 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 14 Block2500.g100030 ⟨a100029, a99965, a99775, a99749, a99739, trivial, trivial, trivial, a99738, trivial⟩

theorem a100031 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block2500.g100031 ⟨a100030, a99592, a98844, a98788, a98770, a98762, trivial⟩

theorem a100032 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2500.g100032 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100033 : GoodAt (mkPar 12 5) tab12 [1, 1, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2500.g100033 ⟨a100032, trivial⟩

theorem a100034 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2500.g100034 ⟨a100033, trivial, trivial⟩

theorem a100035 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2500.g100035 ⟨trivial, trivial, trivial, trivial⟩

theorem a100036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100036 ⟨trivial, a100035, trivial⟩

theorem a100037 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2500.g100037 ⟨trivial, a100036, trivial⟩

theorem a100038 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2500.g100038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2500.g100039 ⟨a100038, a100037, trivial, trivial⟩

theorem a100040 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100040 ⟨trivial, a100039, trivial⟩

theorem a100041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2501.g100041 ⟨a100040, trivial⟩

theorem a100042 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2501.g100042 ⟨trivial, trivial, trivial, trivial⟩

theorem a100043 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100043 ⟨trivial, a100042, trivial⟩

theorem a100044 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100044 ⟨trivial, a100043, trivial⟩

theorem a100045 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2501.g100045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100046 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2501.g100046 ⟨a100045, a100044, trivial, trivial⟩

theorem a100047 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2501.g100047 ⟨trivial, trivial, trivial, trivial⟩

theorem a100048 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100048 ⟨trivial, a100047, trivial⟩

theorem a100049 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100049 ⟨trivial, a100048, trivial⟩

theorem a100050 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2501.g100050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100051 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2501.g100051 ⟨a100050, a100049, trivial, trivial⟩

theorem a100052 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100052 ⟨trivial, a100051, trivial⟩

theorem a100053 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2501.g100053 ⟨trivial, a100052, a100046, trivial⟩

theorem a100054 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2501.g100054 ⟨a100053, a100041, trivial⟩

theorem a100055 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2501.g100055 ⟨trivial, trivial, trivial, trivial⟩

theorem a100056 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100056 ⟨trivial, a100055, trivial⟩

theorem a100057 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100057 ⟨trivial, a100056, trivial⟩

theorem a100058 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2501.g100058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100059 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2501.g100059 ⟨a100058, a100057, trivial, trivial⟩

theorem a100060 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2501.g100060 ⟨trivial, trivial, a100059, trivial⟩

theorem a100061 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2501.g100061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100062 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2501.g100062 ⟨a100061, trivial, trivial⟩

theorem a100063 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100063 ⟨trivial, a100062, trivial⟩

theorem a100064 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2501.g100064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100065 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2501.g100065 ⟨a100064, a100063, trivial, trivial⟩

theorem a100066 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100066 ⟨trivial, a100065, trivial⟩

theorem a100067 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2501.g100067 ⟨trivial, a100066, a100060, trivial, trivial⟩

theorem a100068 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2501.g100068 ⟨trivial, trivial, trivial⟩

theorem a100069 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2501.g100069 ⟨trivial, a100068, trivial⟩

theorem a100070 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2501.g100070 ⟨trivial, a100069, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100071 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2501.g100071 ⟨a100070, trivial, trivial⟩

theorem a100072 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2501.g100072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100073 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2501.g100073 ⟨a100072, trivial⟩

theorem a100074 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2501.g100074 ⟨a100073, trivial⟩

theorem a100075 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2501.g100075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100076 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2501.g100076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100077 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2501.g100077 ⟨a100076, trivial⟩

theorem a100078 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2501.g100078 ⟨trivial, a100077, a100075, trivial⟩

theorem a100079 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2501.g100079 ⟨a100078, a100074, a100071, trivial⟩

theorem a100080 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2502.g100080 ⟨trivial, trivial, trivial, trivial⟩

theorem a100081 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2502.g100081 ⟨trivial, trivial, trivial, trivial⟩

theorem a100082 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2502.g100082 ⟨trivial, a100081, trivial⟩

theorem a100083 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2502.g100083 ⟨trivial, a100082, trivial, a100080, trivial⟩

theorem a100084 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2502.g100084 ⟨trivial, trivial, trivial, trivial⟩

theorem a100085 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2502.g100085 ⟨trivial, a100084, trivial⟩

theorem a100086 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2502.g100086 ⟨trivial, a100085, a100083, trivial⟩

theorem a100087 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2502.g100087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100088 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2502.g100088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100089 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2502.g100089 ⟨a100088, trivial, trivial, a100087, trivial⟩

theorem a100090 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2502.g100090 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100091 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2502.g100091 ⟨trivial, trivial, trivial, a100090, trivial⟩

theorem a100092 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2502.g100092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100093 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2502.g100093 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100094 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2502.g100094 ⟨trivial, trivial, a100093, trivial⟩

theorem a100095 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2502.g100095 ⟨trivial, a100094, trivial⟩

theorem a100096 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2502.g100096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100097 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2502.g100097 ⟨a100096, a100095, a100092, a100091, trivial, trivial, trivial, a100089, trivial⟩

theorem a100098 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2502.g100098 ⟨a100097, a100086, trivial, trivial⟩

theorem a100099 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2502.g100099 ⟨trivial, a100098, trivial⟩

theorem a100100 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2502.g100100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100101 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2502.g100101 ⟨a100100, trivial, trivial, trivial⟩

theorem a100102 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2502.g100102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100103 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2502.g100103 ⟨a100102, trivial⟩

theorem a100104 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2502.g100104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100105 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2502.g100105 ⟨a100104, trivial⟩

theorem a100106 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2502.g100106 ⟨trivial, a100105, a100103, trivial, trivial⟩

theorem a100107 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2502.g100107 ⟨trivial, trivial, trivial, trivial⟩

theorem a100108 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2502.g100108 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100109 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2502.g100109 ⟨trivial, trivial, a100108, trivial⟩

theorem a100110 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2502.g100110 ⟨trivial, a100109, trivial⟩

theorem a100111 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2502.g100111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100112 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2502.g100112 ⟨a100111, a100110, trivial, trivial, trivial⟩

theorem a100113 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2502.g100113 ⟨trivial, a100112, trivial⟩

theorem a100114 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 70 Block2502.g100114 ⟨trivial, a100113, a100107, a100106, trivial, trivial, a100101, trivial⟩

theorem a100115 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2502.g100115 ⟨a100114, a100099, a100079, a100067, trivial, trivial⟩

theorem a100116 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2502.g100116 ⟨a100115, a100054, trivial, trivial⟩

theorem a100117 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2502.g100117 ⟨trivial, trivial, trivial⟩

theorem a100118 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2502.g100118 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100119 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2502.g100119 ⟨a100118, trivial, trivial, trivial, a100117, trivial⟩

theorem a100120 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2503.g100120 ⟨a100119, trivial, trivial, trivial, trivial⟩

theorem a100121 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2503.g100121 ⟨trivial, trivial, trivial⟩

theorem a100122 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2503.g100122 ⟨trivial, a100121, trivial⟩

theorem a100123 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2503.g100123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100124 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2503.g100124 ⟨a100123, a100122, trivial, trivial, trivial, trivial⟩

theorem a100125 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2503.g100125 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100126 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2503.g100126 ⟨trivial, a100125, trivial⟩

theorem a100127 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2503.g100127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100128 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2503.g100128 ⟨trivial, trivial, trivial, trivial, trivial, a100127, trivial⟩

theorem a100129 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2503.g100129 ⟨a100128, a100126, trivial, trivial, trivial, a100124, trivial⟩

theorem a100130 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2503.g100130 ⟨a100129, trivial, a100120, trivial⟩

theorem a100131 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2503.g100131 ⟨trivial, trivial, trivial, trivial⟩

theorem a100132 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2503.g100132 ⟨trivial, a100131, trivial⟩

theorem a100133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2503.g100133 ⟨a100132, a100130, trivial⟩

theorem a100134 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2503.g100134 ⟨trivial, trivial, trivial, trivial⟩

theorem a100135 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2503.g100135 ⟨trivial, trivial, trivial⟩

theorem a100136 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2503.g100136 ⟨trivial, a100135, a100134, trivial⟩

theorem a100137 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2503.g100137 ⟨a100136, a100133, trivial⟩

theorem a100138 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2503.g100138 ⟨trivial, trivial, trivial⟩

theorem a100139 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2503.g100139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100140 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2503.g100140 ⟨trivial, a100139, trivial⟩

theorem a100141 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2503.g100141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100140, trivial⟩

theorem a100142 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2503.g100142 ⟨a100141, trivial, a100138, trivial, trivial⟩

theorem a100143 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2503.g100143 ⟨trivial, trivial, trivial⟩

theorem a100144 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2503.g100144 ⟨trivial, a100143, trivial⟩

theorem a100145 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2503.g100145 ⟨trivial, a100144, trivial, trivial, trivial, trivial⟩

theorem a100146 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2503.g100146 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100147 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2503.g100147 ⟨trivial, a100146, trivial⟩

theorem a100148 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2503.g100148 ⟨trivial, a100147, trivial, trivial, trivial, trivial, trivial, a100145, trivial⟩

theorem a100149 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2503.g100149 ⟨a100148, trivial, trivial, a100142, trivial⟩

theorem a100150 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2503.g100150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100151 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2503.g100151 ⟨a100150, trivial, trivial, trivial, trivial, trivial⟩

theorem a100152 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2503.g100152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100153 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2503.g100153 ⟨trivial, a100152, trivial⟩

theorem a100154 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2503.g100154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100155 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2503.g100155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100154, trivial⟩

theorem a100156 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2503.g100156 ⟨a100155, a100153, trivial, a100151, trivial⟩

theorem a100157 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2503.g100157 ⟨trivial, a100156, trivial⟩

theorem a100158 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2503.g100158 ⟨trivial, trivial, trivial, trivial⟩

theorem a100159 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2503.g100159 ⟨a100158, a100157, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
