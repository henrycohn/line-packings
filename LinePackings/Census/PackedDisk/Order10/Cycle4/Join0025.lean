module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0100
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0101
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0102
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0103
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0024

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a4000 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0100.g4000 ⟨trivial, a3999, trivial, trivial⟩

theorem a4001 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0100.g4001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4002 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0100.g4002 ⟨a4001, trivial, trivial, trivial⟩

theorem a4003 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0100.g4003 ⟨trivial, a4002, trivial⟩

theorem a4004 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0100.g4004 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4005 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0100.g4005 ⟨a4004, a4003, trivial⟩

theorem a4006 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0100.g4006 ⟨trivial, trivial, trivial, trivial⟩

theorem a4007 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0100.g4007 ⟨trivial, a4006, trivial⟩

theorem a4008 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0100.g4008 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4009 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0100.g4009 ⟨a4008, a4007, trivial⟩

theorem a4010 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0100.g4010 ⟨trivial, a4009, trivial⟩

theorem a4011 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0100.g4011 ⟨trivial, trivial, trivial⟩

theorem a4012 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0100.g4012 ⟨trivial, trivial, a4011, trivial⟩

theorem a4013 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0100.g4013 ⟨trivial, trivial, trivial, trivial⟩

theorem a4014 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0100.g4014 ⟨trivial, a4013, trivial⟩

theorem a4015 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0100.g4015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4016 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0100.g4016 ⟨a4015, a4014, trivial, trivial, trivial, trivial, a4012, trivial⟩

theorem a4017 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0100.g4017 ⟨a4016, a4010, a4005, trivial⟩

theorem a4018 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0100.g4018 ⟨trivial, a4017, trivial⟩

theorem a4019 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0100.g4019 ⟨trivial, trivial, trivial, trivial⟩

theorem a4020 : GoodAt (mkPar 10 4) tab10 [0, 7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0100.g4020 ⟨trivial, trivial, trivial, a4019, trivial⟩

theorem a4021 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0100.g4021 ⟨trivial, trivial, trivial, trivial⟩

theorem a4022 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0100.g4022 ⟨trivial, trivial, trivial, trivial⟩

theorem a4023 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0100.g4023 ⟨trivial, a4022, trivial⟩

theorem a4024 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0100.g4024 ⟨trivial, a4023, trivial, a4021, trivial⟩

theorem a4025 : GoodAt (mkPar 10 4) tab10 [6, 7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0100.g4025 ⟨trivial, a4024, trivial⟩

theorem a4026 : GoodAt (mkPar 10 4) tab10 [7, 7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0100.g4026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4027 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0100.g4027 ⟨a4026, a4025, trivial, trivial, trivial, trivial, trivial, a4020, trivial⟩

theorem a4028 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0100.g4028 ⟨a4027, a4018, trivial, a4000, a3997, trivial, trivial, a3993, trivial⟩

theorem a4029 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0100.g4029 ⟨a4028, a3986, trivial, trivial⟩

theorem a4030 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0100.g4030 ⟨trivial, trivial, trivial⟩

theorem a4031 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0100.g4031 ⟨trivial, trivial, trivial⟩

theorem a4032 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0100.g4032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4033 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0100.g4033 ⟨a4032, trivial, trivial, trivial, a4031, trivial⟩

theorem a4034 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0100.g4034 ⟨a4033, a4030, trivial⟩

theorem a4035 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0100.g4035 ⟨trivial, trivial, trivial⟩

theorem a4036 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0100.g4036 ⟨trivial, trivial, trivial⟩

theorem a4037 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0100.g4037 ⟨trivial, a4036, trivial⟩

theorem a4038 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0100.g4038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4039 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0100.g4039 ⟨a4038, a4037, a4035, trivial⟩

theorem a4040 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0101.g4040 ⟨trivial, trivial, trivial, trivial⟩

theorem a4041 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0101.g4041 ⟨trivial, a4040, trivial⟩

theorem a4042 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0101.g4042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4043 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0101.g4043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4042, trivial⟩

theorem a4044 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0101.g4044 ⟨a4043, a4041, trivial, trivial, trivial, a4039, trivial⟩

theorem a4045 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0101.g4045 ⟨a4044, a4034, trivial⟩

theorem a4046 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0101.g4046 ⟨trivial, a4045, trivial⟩

theorem a4047 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0101.g4047 ⟨trivial, trivial, trivial⟩

theorem a4048 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0101.g4048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4049 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0101.g4049 ⟨a4048, trivial, a4047, trivial⟩

theorem a4050 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0101.g4050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4051 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0101.g4051 ⟨a4050, trivial, trivial, trivial⟩

theorem a4052 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0101.g4052 ⟨trivial, trivial, trivial, trivial⟩

theorem a4053 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0101.g4053 ⟨trivial, a4052, trivial⟩

theorem a4054 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0101.g4054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4055 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0101.g4055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4054, trivial⟩

theorem a4056 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0101.g4056 ⟨a4055, a4053, a4051, trivial⟩

theorem a4057 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0101.g4057 ⟨trivial, a4056, trivial⟩

theorem a4058 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0101.g4058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4059 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0101.g4059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4060 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0101.g4060 ⟨trivial, a4059, trivial⟩

theorem a4061 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0101.g4061 ⟨trivial, a4060, trivial, trivial, trivial, trivial, a4058, trivial⟩

theorem a4062 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0101.g4062 ⟨a4061, a4057, trivial, trivial, trivial, trivial, a4049, trivial⟩

theorem a4063 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0101.g4063 ⟨a4062, a4046, trivial, trivial⟩

theorem a4064 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0101.g4064 ⟨trivial, trivial, trivial, trivial⟩

theorem a4065 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0101.g4065 ⟨trivial, a4064, trivial⟩

theorem a4066 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0101.g4066 ⟨a4065, a4063, trivial⟩

theorem a4067 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0101.g4067 ⟨trivial, trivial, trivial, trivial⟩

theorem a4068 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0101.g4068 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4069 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0101.g4069 ⟨a4068, trivial, trivial, trivial⟩

theorem a4070 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0101.g4070 ⟨trivial, a4069, trivial⟩

theorem a4071 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0101.g4071 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4072 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0101.g4072 ⟨a4071, a4070, trivial⟩

theorem a4073 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0101.g4073 ⟨trivial, trivial, trivial⟩

theorem a4074 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0101.g4074 ⟨trivial, trivial, a4073, trivial⟩

theorem a4075 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0101.g4075 ⟨trivial, trivial, trivial, trivial⟩

theorem a4076 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0101.g4076 ⟨trivial, a4075, trivial⟩

theorem a4077 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0101.g4077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4078 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0101.g4078 ⟨a4077, a4076, trivial, trivial, trivial, trivial, a4074, trivial⟩

theorem a4079 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0101.g4079 ⟨a4078, trivial, a4072, trivial⟩

theorem a4080 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4080 ⟨trivial, a4079, trivial⟩

theorem a4081 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0102.g4081 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4082 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 3, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0102.g4082 ⟨trivial, trivial, trivial, trivial⟩

theorem a4083 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 7, 3, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0102.g4083 ⟨trivial, trivial, trivial, trivial⟩

theorem a4084 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 3, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4084 ⟨trivial, a4083, trivial⟩

theorem a4085 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0102.g4085 ⟨trivial, a4084, trivial, a4082, trivial⟩

theorem a4086 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4086 ⟨trivial, a4085, trivial⟩

theorem a4087 : GoodAt (mkPar 10 4) tab10 [8, 3, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0102.g4087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4088 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0102.g4088 ⟨a4087, a4086, trivial, trivial, trivial, trivial, trivial, trivial, a4081, trivial⟩

theorem a4089 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0102.g4089 ⟨a4088, a4080, a4067, trivial, trivial⟩

theorem a4090 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0102.g4090 ⟨trivial, trivial, trivial, trivial⟩

theorem a4091 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0102.g4091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4092 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0102.g4092 ⟨a4091, trivial, trivial, a4090, trivial⟩

theorem a4093 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4093 ⟨trivial, a4092, trivial⟩

theorem a4094 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0102.g4094 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4095 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4095 ⟨trivial, a4094, trivial⟩

theorem a4096 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0102.g4096 ⟨trivial, a4095, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4097 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0102.g4097 ⟨a4096, a4093, trivial, trivial, trivial⟩

theorem a4098 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4098 ⟨trivial, a4097, trivial⟩

theorem a4099 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4099 ⟨trivial, a4098, trivial⟩

theorem a4100 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0102.g4100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4101 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0102.g4101 ⟨a4100, trivial, trivial⟩

theorem a4102 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0102.g4102 ⟨trivial, trivial, trivial, trivial⟩

theorem a4103 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0102.g4103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4102, trivial⟩

theorem a4104 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0102.g4104 ⟨a4103, trivial, a4101, trivial⟩

theorem a4105 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4105 ⟨trivial, a4104, trivial⟩

theorem a4106 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0102.g4106 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4107 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4107 ⟨trivial, a4106, trivial⟩

theorem a4108 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0102.g4108 ⟨trivial, a4107, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4109 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0102.g4109 ⟨a4108, a4105, trivial, trivial, trivial⟩

theorem a4110 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4110 ⟨trivial, a4109, trivial⟩

theorem a4111 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0102.g4111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4112 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4112 ⟨trivial, a4111, trivial⟩

theorem a4113 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0102.g4113 ⟨trivial, a4112, trivial, trivial, trivial, trivial⟩

theorem a4114 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0102.g4114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4115 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4115 ⟨trivial, a4114, trivial⟩

theorem a4116 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0102.g4116 ⟨trivial, a4115, trivial, trivial, trivial, trivial⟩

theorem a4117 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4117 ⟨trivial, a4116, trivial⟩

theorem a4118 : GoodAt (mkPar 10 4) tab10 [3, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0102.g4118 ⟨trivial, a4117, trivial⟩

theorem a4119 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0102.g4119 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4120 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0103.g4120 ⟨trivial, a4119, trivial⟩

theorem a4121 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0103.g4121 ⟨trivial, a4120, trivial, trivial, trivial, trivial⟩

theorem a4122 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0103.g4122 ⟨trivial, a4121, trivial⟩

theorem a4123 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0103.g4123 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4124 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0103.g4124 ⟨a4123, a4122, a4118, trivial, trivial, a4113, trivial⟩

theorem a4125 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0103.g4125 ⟨a4124, a4110, a4099, trivial, trivial, a4089, trivial⟩

theorem a4126 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0103.g4126 ⟨a4125, a4066, trivial, trivial, a4029, trivial⟩

theorem a4127 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0103.g4127 ⟨a4126, a3952, trivial⟩

theorem a4128 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0103.g4128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4129 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0103.g4129 ⟨a4128, trivial, trivial⟩

theorem a4130 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0103.g4130 ⟨trivial, trivial, trivial, trivial⟩

theorem a4131 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0103.g4131 ⟨trivial, a4130, trivial⟩

theorem a4132 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0103.g4132 ⟨trivial, a4131, trivial⟩

theorem a4133 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0103.g4133 ⟨trivial, trivial, trivial⟩

theorem a4134 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0103.g4134 ⟨a4133, trivial⟩

theorem a4135 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0103.g4135 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4136 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0103.g4136 ⟨a4135, a4134, a4132, trivial, a4129, trivial⟩

theorem a4137 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0103.g4137 ⟨a4136, trivial, trivial⟩

theorem a4138 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0103.g4138 ⟨trivial, trivial, trivial⟩

theorem a4139 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0103.g4139 ⟨trivial, a4138, trivial⟩

theorem a4140 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0103.g4140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4141 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0103.g4141 ⟨a4140, a4139, trivial, trivial⟩

theorem a4142 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0103.g4142 ⟨trivial, trivial, trivial, trivial⟩

theorem a4143 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0103.g4143 ⟨a4142, trivial⟩

theorem a4144 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0103.g4144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4145 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0103.g4145 ⟨a4144, a4143, trivial, trivial, a4141, trivial⟩

theorem a4146 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0103.g4146 ⟨a4145, a4137, trivial⟩

theorem a4147 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0103.g4147 ⟨trivial, a4146, trivial⟩

theorem a4148 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0103.g4148 ⟨a4147, a4127, trivial⟩

theorem a4149 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0103.g4149 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4150 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0103.g4150 ⟨trivial, a4149, trivial⟩

theorem a4151 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0103.g4151 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4152 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0103.g4152 ⟨a4151, a4150, trivial, trivial, trivial⟩

theorem a4153 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0103.g4153 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4154 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0103.g4154 ⟨a4153, trivial, a4152, trivial⟩

theorem a4155 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0103.g4155 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4156 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0103.g4156 ⟨a4155, trivial, trivial⟩

theorem a4157 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0103.g4157 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4158 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0103.g4158 ⟨a4157, a4156, a4154, trivial⟩

theorem a4159 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0103.g4159 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
