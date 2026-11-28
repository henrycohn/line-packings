module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0200
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0201
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0202
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0203
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0048
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0049

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a8000 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0200.g8000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8001 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0200.g8001 ⟨trivial, trivial, a8000, trivial⟩

theorem a8002 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0200.g8002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8003 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0200.g8003 ⟨trivial, trivial, trivial, trivial⟩

theorem a8004 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0200.g8004 ⟨trivial, a8003, trivial⟩

theorem a8005 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0200.g8005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8006 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0200.g8006 ⟨a8005, a8004, a8002, a8001, trivial, trivial, trivial, a7999, trivial⟩

theorem a8007 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0200.g8007 ⟨a8006, a7996, trivial, trivial⟩

theorem a8008 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0200.g8008 ⟨trivial, a8007, trivial⟩

theorem a8009 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0200.g8009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8010 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0200.g8010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8011 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0200.g8011 ⟨trivial, a8010, trivial⟩

theorem a8012 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0200.g8012 ⟨trivial, a8011, trivial, trivial⟩

theorem a8013 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0200.g8013 ⟨trivial, trivial, trivial, trivial⟩

theorem a8014 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0200.g8014 ⟨trivial, a8013, trivial⟩

theorem a8015 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0200.g8015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8016 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0200.g8016 ⟨a8015, a8014, trivial, trivial, trivial⟩

theorem a8017 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0200.g8017 ⟨trivial, a8016, trivial⟩

theorem a8018 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 174 Block0200.g8018 ⟨trivial, a8017, trivial, a8012, trivial, trivial, trivial, a8009, trivial⟩

theorem a8019 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0200.g8019 ⟨a8018, a8008, a7990, trivial, trivial⟩

theorem a8020 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0200.g8020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8021 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0200.g8021 ⟨trivial, a8020, trivial⟩

theorem a8022 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0200.g8022 ⟨a8021, a8019, trivial⟩

theorem a8023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0200.g8023 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8024 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0200.g8024 ⟨trivial, trivial, trivial, trivial, a8023, trivial⟩

theorem a8025 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0200.g8025 ⟨trivial, trivial, trivial, trivial⟩

theorem a8026 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0200.g8026 ⟨trivial, trivial, a8025, trivial⟩

theorem a8027 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0200.g8027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8028 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0200.g8028 ⟨trivial, trivial, a8027, trivial⟩

theorem a8029 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0200.g8029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8030 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0200.g8030 ⟨a8029, trivial, a8028, trivial, trivial⟩

theorem a8031 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0200.g8031 ⟨trivial, a8030, trivial⟩

theorem a8032 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0200.g8032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8033 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0200.g8033 ⟨a8032, a8031, a8026, a8024, trivial, trivial⟩

theorem a8034 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0200.g8034 ⟨trivial, trivial, trivial, trivial⟩

theorem a8035 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0200.g8035 ⟨trivial, trivial, a8034, trivial⟩

theorem a8036 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0200.g8036 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8037 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0200.g8037 ⟨trivial, a8036, trivial⟩

theorem a8038 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0200.g8038 ⟨trivial, a8037, trivial, trivial, trivial, trivial⟩

theorem a8039 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0200.g8039 ⟨trivial, trivial, trivial, trivial⟩

theorem a8040 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0201.g8040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8041 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 11 Block0201.g8041 ⟨a8040, trivial, a8039, trivial, trivial, trivial⟩

theorem a8042 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8042 ⟨trivial, a8041, trivial⟩

theorem a8043 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0201.g8043 ⟨trivial, a8042, trivial, trivial, trivial, trivial⟩

theorem a8044 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8044 ⟨trivial, a8043, trivial⟩

theorem a8045 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0201.g8045 ⟨trivial, a8044, a8038, trivial⟩

theorem a8046 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0201.g8046 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8047 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0201.g8047 ⟨trivial, trivial, trivial, trivial⟩

theorem a8048 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0201.g8048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8049 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0201.g8049 ⟨a8048, trivial, a8047, trivial, trivial⟩

theorem a8050 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8050 ⟨trivial, a8049, trivial⟩

theorem a8051 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0201.g8051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8052 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0201.g8052 ⟨a8051, a8050, trivial, a8046, trivial, trivial⟩

theorem a8053 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8053 ⟨trivial, a8052, trivial⟩

theorem a8054 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0201.g8054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8055 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0201.g8055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a8054, trivial⟩

theorem a8056 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0201.g8056 ⟨a8055, a8053, a8045, a8035, trivial, trivial, trivial, a8033, trivial⟩

theorem a8057 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0201.g8057 ⟨a8056, a8022, a7979, trivial, trivial, a7943, trivial⟩

theorem a8058 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0201.g8058 ⟨a8057, a7868, a7735, trivial⟩

theorem a8059 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0201.g8059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8060 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0201.g8060 ⟨a8059, trivial, trivial, trivial⟩

theorem a8061 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0201.g8061 ⟨trivial, trivial, trivial, trivial⟩

theorem a8062 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8062 ⟨trivial, a8061, trivial⟩

theorem a8063 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8063 ⟨trivial, a8062, trivial⟩

theorem a8064 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0201.g8064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8065 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0201.g8065 ⟨a8064, a8063, trivial, trivial⟩

theorem a8066 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8066 ⟨trivial, a8065, trivial⟩

theorem a8067 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0201.g8067 ⟨trivial, a8066, a8060, trivial⟩

theorem a8068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0201.g8068 ⟨trivial, trivial, trivial, trivial⟩

theorem a8069 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0201.g8069 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8070 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8070 ⟨trivial, a8069, trivial⟩

theorem a8071 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0201.g8071 ⟨trivial, a8070, trivial, trivial⟩

theorem a8072 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 110 Block0201.g8072 ⟨trivial, trivial, a8071, trivial, trivial, trivial, a8068, trivial⟩

theorem a8073 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0201.g8073 ⟨a8072, a8067, trivial, trivial⟩

theorem a8074 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0201.g8074 ⟨trivial, trivial, trivial⟩

theorem a8075 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8075 ⟨trivial, a8074, trivial⟩

theorem a8076 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0201.g8076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8077 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0201.g8077 ⟨a8076, a8075, trivial, trivial⟩

theorem a8078 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0201.g8078 ⟨a8077, trivial⟩

theorem a8079 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0201.g8079 ⟨trivial, a8078, trivial⟩

theorem a8080 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0202.g8080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8081 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0202.g8081 ⟨a8080, a8079, trivial, trivial⟩

theorem a8082 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0202.g8082 ⟨a8081, trivial⟩

theorem a8083 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0202.g8083 ⟨trivial, trivial, trivial, trivial⟩

theorem a8084 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8084 ⟨trivial, a8083, trivial⟩

theorem a8085 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0202.g8085 ⟨trivial, a8084, trivial, trivial, trivial⟩

theorem a8086 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0202.g8086 ⟨trivial, trivial, trivial, trivial⟩

theorem a8087 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0202.g8087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8088 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0202.g8088 ⟨a8087, trivial⟩

theorem a8089 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 38 Block0202.g8089 ⟨trivial, a8088, a8086, trivial, trivial, a8085, trivial⟩

theorem a8090 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0202.g8090 ⟨a8089, a8082, a8073, trivial⟩

theorem a8091 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0202.g8091 ⟨trivial, trivial, trivial, trivial⟩

theorem a8092 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8092 ⟨trivial, a8091, trivial⟩

theorem a8093 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0202.g8093 ⟨a8092, a8090, trivial⟩

theorem a8094 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0202.g8094 ⟨a8093, a8058, trivial⟩

theorem a8095 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0202.g8095 ⟨trivial, trivial, trivial⟩

theorem a8096 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0202.g8096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8097 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0202.g8097 ⟨a8096, a8095, trivial, trivial⟩

theorem a8098 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0202.g8098 ⟨trivial, trivial, trivial⟩

theorem a8099 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8099 ⟨trivial, a8098, trivial⟩

theorem a8100 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0202.g8100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8101 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0202.g8101 ⟨a8100, a8099, trivial, trivial⟩

theorem a8102 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0202.g8102 ⟨trivial, trivial, trivial, trivial⟩

theorem a8103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8103 ⟨trivial, a8102, trivial⟩

theorem a8104 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8104 ⟨trivial, a8103, trivial⟩

theorem a8105 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0202.g8105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8106 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0202.g8106 ⟨a8105, a8104, trivial, trivial⟩

theorem a8107 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8107 ⟨trivial, a8106, trivial⟩

theorem a8108 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0202.g8108 ⟨trivial, a8107, trivial, a8101, trivial⟩

theorem a8109 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0202.g8109 ⟨trivial, trivial, trivial, trivial⟩

theorem a8110 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8110 ⟨trivial, a8109, trivial⟩

theorem a8111 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8111 ⟨trivial, a8110, trivial⟩

theorem a8112 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0202.g8112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8113 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0202.g8113 ⟨a8112, a8111, trivial, trivial⟩

theorem a8114 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0202.g8114 ⟨trivial, a8113, trivial⟩

theorem a8115 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0202.g8115 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8116 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0202.g8116 ⟨a8115, a8114, a8108, a8097, trivial⟩

theorem a8117 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0202.g8117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8118 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0202.g8118 ⟨trivial, trivial, a8117, trivial⟩

theorem a8119 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0202.g8119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8120 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0203.g8120 ⟨a8119, a8118, trivial, trivial⟩

theorem a8121 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0203.g8121 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8122 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0203.g8122 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8123 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0203.g8123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8124 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8124 ⟨trivial, a8123, trivial⟩

theorem a8125 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0203.g8125 ⟨trivial, a8124, trivial, a8122, trivial⟩

theorem a8126 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0203.g8126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8127 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8127 ⟨trivial, a8126, trivial⟩

theorem a8128 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 21 Block0203.g8128 ⟨trivial, a8127, trivial, a8125, trivial, trivial⟩

theorem a8129 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0203.g8129 ⟨trivial, trivial, trivial, trivial⟩

theorem a8130 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8130 ⟨trivial, a8129, trivial⟩

theorem a8131 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0203.g8131 ⟨trivial, a8130, trivial, trivial, trivial⟩

theorem a8132 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0203.g8132 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8133 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0203.g8133 ⟨trivial, trivial, a8132, trivial⟩

theorem a8134 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0203.g8134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8135 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0203.g8135 ⟨a8134, a8133, trivial, trivial⟩

theorem a8136 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8136 ⟨trivial, a8135, trivial⟩

theorem a8137 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0203.g8137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8138 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0203.g8138 ⟨a8137, a8136, a8131, a8128, a8121, trivial, trivial, a8120, trivial⟩

theorem a8139 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0203.g8139 ⟨a8138, a8116, trivial, trivial⟩

theorem a8140 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0203.g8140 ⟨trivial, trivial, trivial⟩

theorem a8141 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0203.g8141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8142 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0203.g8142 ⟨a8141, a8140, trivial, trivial⟩

theorem a8143 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8143 ⟨trivial, a8142, trivial⟩

theorem a8144 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8144 ⟨trivial, a8143, trivial⟩

theorem a8145 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0203.g8145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8146 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0203.g8146 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8147 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8147 ⟨trivial, a8146, trivial⟩

theorem a8148 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8148 ⟨trivial, a8147, trivial⟩

theorem a8149 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 110 Block0203.g8149 ⟨trivial, trivial, a8148, trivial, trivial, trivial, a8145, trivial⟩

theorem a8150 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0203.g8150 ⟨a8149, a8144, trivial, trivial⟩

theorem a8151 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0203.g8151 ⟨trivial, trivial, trivial, trivial⟩

theorem a8152 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8152 ⟨trivial, a8151, trivial⟩

theorem a8153 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8153 ⟨trivial, a8152, trivial⟩

theorem a8154 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0203.g8154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8155 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0203.g8155 ⟨a8154, a8153, trivial, trivial⟩

theorem a8156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8156 ⟨trivial, a8155, trivial⟩

theorem a8157 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8157 ⟨trivial, a8156, trivial⟩

theorem a8158 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0203.g8158 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8159 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0203.g8159 ⟨trivial, a8158, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
