module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0200
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0201
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0202
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0203
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0049

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a8000 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0200.g8000 ⟨trivial, trivial, trivial, trivial⟩

theorem a8001 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0200.g8001 ⟨trivial, trivial, a8000, trivial⟩

theorem a8002 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0200.g8002 ⟨trivial, a8001, trivial⟩

theorem a8003 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0200.g8003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8004 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0200.g8004 ⟨a8003, a8002, trivial, trivial, trivial, trivial, trivial, a7999, trivial⟩

theorem a8005 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0200.g8005 ⟨a8004, a7998, trivial, trivial⟩

theorem a8006 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0200.g8006 ⟨trivial, trivial, trivial, trivial⟩

theorem a8007 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0200.g8007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8008 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0200.g8008 ⟨a8007, trivial, trivial, trivial⟩

theorem a8009 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0200.g8009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8010 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0200.g8010 ⟨trivial, trivial, trivial, trivial, trivial, a8009, trivial⟩

theorem a8011 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0200.g8011 ⟨a8010, trivial, a8008, trivial⟩

theorem a8012 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0200.g8012 ⟨trivial, a8011, trivial⟩

theorem a8013 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0200.g8013 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8014 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0200.g8014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8015 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0200.g8015 ⟨trivial, a8014, trivial⟩

theorem a8016 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0200.g8016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8017 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0200.g8017 ⟨a8016, a8015, trivial, trivial, trivial, trivial, trivial, a8013, trivial⟩

theorem a8018 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0200.g8018 ⟨a8017, a8012, a8006, trivial, trivial⟩

theorem a8019 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0200.g8019 ⟨trivial, a8018, trivial⟩

theorem a8020 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0200.g8020 ⟨trivial, trivial, trivial, trivial⟩

theorem a8021 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0200.g8021 ⟨trivial, trivial, a8020, trivial⟩

theorem a8022 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0200.g8022 ⟨trivial, a8021, trivial⟩

theorem a8023 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0200.g8023 ⟨trivial, a8022, trivial, trivial, trivial⟩

theorem a8024 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0200.g8024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8025 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0200.g8025 ⟨trivial, a8024, trivial⟩

theorem a8026 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0200.g8026 ⟨trivial, a8025, trivial, trivial, trivial, trivial⟩

theorem a8027 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0200.g8027 ⟨trivial, a8026, trivial⟩

theorem a8028 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0200.g8028 ⟨trivial, a8027, trivial, trivial, a8023, trivial⟩

theorem a8029 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0200.g8029 ⟨a8028, a8019, trivial, trivial, a8005, trivial⟩

theorem a8030 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0200.g8030 ⟨a8029, a7990, trivial, a7950, trivial⟩

theorem a8031 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0200.g8031 ⟨a8030, a7921, trivial⟩

theorem a8032 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0200.g8032 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8033 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0200.g8033 ⟨a8032, trivial, trivial⟩

theorem a8034 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0200.g8034 ⟨a8033, trivial⟩

theorem a8035 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0200.g8035 ⟨trivial, a8034, trivial⟩

theorem a8036 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0200.g8036 ⟨trivial, trivial, trivial, trivial⟩

theorem a8037 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0200.g8037 ⟨trivial, trivial, trivial, trivial⟩

theorem a8038 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0200.g8038 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8039 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0200.g8039 ⟨a8038, a8037, trivial⟩

theorem a8040 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0201.g8040 ⟨trivial, trivial, trivial, trivial⟩

theorem a8041 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0201.g8041 ⟨trivial, trivial, trivial, trivial, a8040, trivial⟩

theorem a8042 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0201.g8042 ⟨a8041, a8039, trivial⟩

theorem a8043 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0201.g8043 ⟨trivial, a8042, trivial⟩

theorem a8044 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0201.g8044 ⟨trivial, trivial, trivial, trivial⟩

theorem a8045 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0201.g8045 ⟨trivial, trivial, trivial, trivial⟩

theorem a8046 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0201.g8046 ⟨trivial, trivial, a8045, trivial⟩

theorem a8047 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0201.g8047 ⟨trivial, a8046, trivial⟩

theorem a8048 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0201.g8048 ⟨trivial, a8047, trivial, trivial, trivial, trivial, a8044, trivial⟩

theorem a8049 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0201.g8049 ⟨a8048, a8043, a8036, trivial, trivial, a8035, trivial⟩

theorem a8050 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0201.g8050 ⟨a8049, trivial, trivial⟩

theorem a8051 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0201.g8051 ⟨trivial, trivial, trivial⟩

theorem a8052 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0201.g8052 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8053 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0201.g8053 ⟨a8052, a8051, trivial⟩

theorem a8054 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0201.g8054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8055 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0201.g8055 ⟨a8054, trivial, a8053, trivial⟩

theorem a8056 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0201.g8056 ⟨trivial, trivial, trivial, trivial⟩

theorem a8057 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0201.g8057 ⟨trivial, trivial, trivial, trivial⟩

theorem a8058 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0201.g8058 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8059 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0201.g8059 ⟨a8058, a8057, trivial⟩

theorem a8060 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0201.g8060 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8061 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0201.g8061 ⟨a8060, a8059, trivial⟩

theorem a8062 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0201.g8062 ⟨trivial, a8061, trivial⟩

theorem a8063 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0201.g8063 ⟨trivial, trivial, trivial, trivial⟩

theorem a8064 : GoodAt (mkPar 10 4) tab10 [0, 6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0201.g8064 ⟨trivial, trivial, trivial, a8063, trivial⟩

theorem a8065 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0201.g8065 ⟨trivial, trivial, trivial, trivial⟩

theorem a8066 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0201.g8066 ⟨trivial, trivial, a8065, trivial⟩

theorem a8067 : GoodAt (mkPar 10 4) tab10 [6, 6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0201.g8067 ⟨trivial, a8066, trivial⟩

theorem a8068 : GoodAt (mkPar 10 4) tab10 [7, 6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0201.g8068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8069 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0201.g8069 ⟨a8068, a8067, trivial, trivial, trivial, trivial, trivial, a8064, trivial⟩

theorem a8070 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0201.g8070 ⟨a8069, a8062, a8056, trivial, trivial, trivial, a8055, trivial⟩

theorem a8071 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0201.g8071 ⟨a8070, trivial, trivial⟩

theorem a8072 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0201.g8072 ⟨trivial, a8071, trivial⟩

theorem a8073 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0201.g8073 ⟨trivial, trivial, trivial⟩

theorem a8074 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0201.g8074 ⟨a8073, trivial⟩

theorem a8075 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0201.g8075 ⟨trivial, a8074, trivial⟩

theorem a8076 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0201.g8076 ⟨trivial, a8075, trivial⟩

theorem a8077 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0201.g8077 ⟨trivial, trivial, trivial, trivial⟩

theorem a8078 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0201.g8078 ⟨trivial, a8077, trivial⟩

theorem a8079 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0201.g8079 ⟨trivial, a8078, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8080 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0202.g8080 ⟨a8079, a8076, trivial, trivial⟩

theorem a8081 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0202.g8081 ⟨trivial, trivial, trivial, trivial⟩

theorem a8082 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0202.g8082 ⟨trivial, a8081, trivial⟩

theorem a8083 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0202.g8083 ⟨trivial, a8082, trivial, trivial⟩

theorem a8084 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0202.g8084 ⟨trivial, trivial, trivial⟩

theorem a8085 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0202.g8085 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8086 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0202.g8086 ⟨a8085, a8084, trivial⟩

theorem a8087 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0202.g8087 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8088 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0202.g8088 ⟨a8087, a8086, trivial⟩

theorem a8089 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0202.g8089 ⟨trivial, a8088, trivial⟩

theorem a8090 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0202.g8090 ⟨trivial, trivial, trivial, trivial⟩

theorem a8091 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0202.g8091 ⟨trivial, trivial, trivial, trivial⟩

theorem a8092 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0202.g8092 ⟨trivial, trivial, a8091, trivial⟩

theorem a8093 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0202.g8093 ⟨trivial, a8092, trivial⟩

theorem a8094 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0202.g8094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8095 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0202.g8095 ⟨a8094, a8093, trivial, trivial, trivial, trivial, trivial, a8090, trivial⟩

theorem a8096 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0202.g8096 ⟨a8095, a8089, trivial, trivial⟩

theorem a8097 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0202.g8097 ⟨trivial, a8096, trivial⟩

theorem a8098 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0202.g8098 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8099 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0202.g8099 ⟨trivial, trivial, trivial, trivial⟩

theorem a8100 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0202.g8100 ⟨trivial, a8099, trivial⟩

theorem a8101 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0202.g8101 ⟨trivial, a8100, trivial, trivial, trivial⟩

theorem a8102 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0202.g8102 ⟨trivial, a8101, trivial⟩

theorem a8103 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0202.g8103 ⟨trivial, a8102, trivial, trivial, trivial, trivial, trivial, a8098, trivial⟩

theorem a8104 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0202.g8104 ⟨a8103, a8097, trivial, a8083, trivial, trivial, a8080, trivial⟩

theorem a8105 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0202.g8105 ⟨a8104, a8072, a8050, trivial⟩

theorem a8106 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0202.g8106 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8107 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0202.g8107 ⟨a8106, trivial, trivial⟩

theorem a8108 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0202.g8108 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8109 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0202.g8109 ⟨a8108, a8107, trivial⟩

theorem a8110 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0202.g8110 ⟨trivial, trivial, trivial, trivial⟩

theorem a8111 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0202.g8111 ⟨trivial, trivial, a8110, trivial⟩

theorem a8112 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0202.g8112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8113 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0202.g8113 ⟨trivial, trivial, trivial, trivial, trivial, a8112, trivial⟩

theorem a8114 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0202.g8114 ⟨a8113, trivial, trivial, trivial, a8111, trivial⟩

theorem a8115 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0202.g8115 ⟨a8114, a8109, trivial⟩

theorem a8116 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0202.g8116 ⟨trivial, a8115, trivial⟩

theorem a8117 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0202.g8117 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8118 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0202.g8118 ⟨a8117, trivial, trivial⟩

theorem a8119 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0202.g8119 ⟨trivial, trivial, trivial⟩

theorem a8120 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0203.g8120 ⟨trivial, trivial, trivial, trivial⟩

theorem a8121 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0203.g8121 ⟨trivial, trivial, trivial, trivial, trivial, a8120, trivial⟩

theorem a8122 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0203.g8122 ⟨a8121, trivial, a8119, trivial⟩

theorem a8123 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8123 ⟨trivial, a8122, trivial⟩

theorem a8124 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0203.g8124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8125 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8125 ⟨trivial, a8124, trivial⟩

theorem a8126 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0203.g8126 ⟨trivial, a8125, trivial, trivial, trivial, trivial, trivial⟩

theorem a8127 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0203.g8127 ⟨a8126, a8123, trivial, trivial, trivial, a8118, trivial⟩

theorem a8128 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0203.g8128 ⟨a8127, a8116, trivial, trivial⟩

theorem a8129 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0203.g8129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8130 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0203.g8130 ⟨a8129, trivial, trivial⟩

theorem a8131 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0203.g8131 ⟨trivial, trivial, trivial, trivial⟩

theorem a8132 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0203.g8132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8133 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0203.g8133 ⟨trivial, trivial, trivial, trivial, trivial, a8132, trivial⟩

theorem a8134 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0203.g8134 ⟨a8133, trivial, trivial, trivial, a8131, trivial⟩

theorem a8135 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0203.g8135 ⟨a8134, a8130, trivial⟩

theorem a8136 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8136 ⟨trivial, a8135, trivial⟩

theorem a8137 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0203.g8137 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8138 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0203.g8138 ⟨a8137, trivial, trivial⟩

theorem a8139 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0203.g8139 ⟨trivial, trivial, trivial, trivial⟩

theorem a8140 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0203.g8140 ⟨trivial, trivial, trivial, trivial, trivial, a8139, trivial⟩

theorem a8141 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0203.g8141 ⟨a8140, trivial, a8138, trivial⟩

theorem a8142 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0203.g8142 ⟨trivial, trivial, trivial⟩

theorem a8143 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8143 ⟨trivial, a8142, trivial⟩

theorem a8144 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8144 ⟨trivial, a8143, trivial⟩

theorem a8145 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0203.g8145 ⟨trivial, trivial, trivial⟩

theorem a8146 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0203.g8146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8147 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0203.g8147 ⟨a8146, trivial, a8145, trivial⟩

theorem a8148 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8148 ⟨trivial, a8147, trivial⟩

theorem a8149 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0203.g8149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8150 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0203.g8150 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8151 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8151 ⟨trivial, a8150, trivial⟩

theorem a8152 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0203.g8152 ⟨trivial, a8151, trivial, trivial, trivial, trivial, a8149, trivial⟩

theorem a8153 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0203.g8153 ⟨a8152, a8148, a8144, trivial, trivial, trivial, a8141, trivial⟩

theorem a8154 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0203.g8154 ⟨a8153, a8136, trivial, trivial⟩

theorem a8155 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8155 ⟨trivial, a8154, trivial⟩

theorem a8156 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0203.g8156 ⟨trivial, trivial, trivial⟩

theorem a8157 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0203.g8157 ⟨trivial, a8156, trivial⟩

theorem a8158 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0203.g8158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8159 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0203.g8159 ⟨a8158, a8157, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
