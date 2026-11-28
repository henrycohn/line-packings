module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0100
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0101
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0102
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0103
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0024

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a4000 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0100.g4000 ⟨a3999, a3998, a3993, trivial⟩

theorem a4001 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4001 ⟨trivial, a4000, trivial⟩

theorem a4002 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0100.g4002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4003 : GoodAt (mkPar 11 5) tab11 [6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4003 ⟨trivial, a4002, trivial⟩

theorem a4004 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block0100.g4004 ⟨trivial, a4003, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4005 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0100.g4005 ⟨a4004, a4001, a3991, trivial, trivial, trivial, a3990, trivial⟩

theorem a4006 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0100.g4006 ⟨a4005, a3984, a3950, a3943, trivial⟩

theorem a4007 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0100.g4007 ⟨trivial, trivial, trivial, trivial⟩

theorem a4008 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0100.g4008 ⟨trivial, trivial, trivial⟩

theorem a4009 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4009 ⟨trivial, a4008, trivial⟩

theorem a4010 : GoodAt (mkPar 11 5) tab11 [1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0100.g4010 ⟨trivial, a4009, a4007, trivial, trivial⟩

theorem a4011 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0100.g4011 ⟨trivial, trivial, trivial⟩

theorem a4012 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0100.g4012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4013 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0100.g4013 ⟨a4012, trivial, a4011, trivial⟩

theorem a4014 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0100.g4014 ⟨trivial, trivial, a4013, trivial⟩

theorem a4015 : GoodAt (mkPar 11 5) tab11 [0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0100.g4015 ⟨trivial, trivial, trivial, trivial⟩

theorem a4016 : GoodAt (mkPar 11 5) tab11 [1, 2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0100.g4016 ⟨a4015, trivial⟩

theorem a4017 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0100.g4017 ⟨trivial, a4016, trivial, trivial⟩

theorem a4018 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 27 Block0100.g4018 ⟨trivial, trivial, a4017, trivial, trivial, trivial⟩

theorem a4019 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0100.g4019 ⟨a4018, trivial, trivial⟩

theorem a4020 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0100.g4020 ⟨a4019, trivial, trivial⟩

theorem a4021 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0100.g4021 ⟨trivial, trivial, trivial⟩

theorem a4022 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4022 ⟨trivial, a4021, trivial⟩

theorem a4023 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4023 ⟨trivial, a4022, trivial⟩

theorem a4024 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4024 ⟨trivial, a4023, trivial⟩

theorem a4025 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0100.g4025 ⟨trivial, trivial, trivial⟩

theorem a4026 : GoodAt (mkPar 11 5) tab11 [1, 3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4026 ⟨trivial, a4025, trivial⟩

theorem a4027 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0100.g4027 ⟨trivial, a4026, trivial, trivial⟩

theorem a4028 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0100.g4028 ⟨trivial, trivial, trivial⟩

theorem a4029 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4029 ⟨trivial, a4028, trivial⟩

theorem a4030 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4030 ⟨trivial, a4029, trivial⟩

theorem a4031 : GoodAt (mkPar 11 5) tab11 [4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0100.g4031 ⟨trivial, trivial, trivial, trivial⟩

theorem a4032 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block0100.g4032 ⟨trivial, trivial, a4031, trivial, trivial, trivial, trivial, trivial⟩

theorem a4033 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0100.g4033 ⟨a4032, a4030, a4027, trivial, trivial, a4024, trivial⟩

theorem a4034 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0100.g4034 ⟨a4033, a4020, trivial⟩

theorem a4035 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0100.g4035 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4036 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0100.g4036 ⟨a4035, trivial, trivial⟩

theorem a4037 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0100.g4037 ⟨trivial, trivial, trivial⟩

theorem a4038 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0100.g4038 ⟨a4037, trivial⟩

theorem a4039 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0100.g4039 ⟨trivial, a4038, trivial⟩

theorem a4040 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0101.g4040 ⟨trivial, a4039, trivial⟩

theorem a4041 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0101.g4041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4042 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0101.g4042 ⟨a4041, a4040, trivial⟩

theorem a4043 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0101.g4043 ⟨trivial, a4042, trivial⟩

theorem a4044 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0101.g4044 ⟨trivial, a4043, a4036, trivial⟩

theorem a4045 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0101.g4045 ⟨trivial, trivial, trivial⟩

theorem a4046 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0101.g4046 ⟨a4045, trivial⟩

theorem a4047 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0101.g4047 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4048 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0101.g4048 ⟨a4047, trivial, trivial⟩

theorem a4049 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0101.g4049 ⟨a4048, a4046, trivial⟩

theorem a4050 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0101.g4050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4051 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0101.g4051 ⟨a4050, a4049, trivial⟩

theorem a4052 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0101.g4052 ⟨trivial, trivial, trivial, trivial⟩

theorem a4053 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0101.g4053 ⟨trivial, trivial, trivial, trivial⟩

theorem a4054 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0101.g4054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4055 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block0101.g4055 ⟨a4054, trivial, a4053, trivial, trivial, a4052, trivial⟩

theorem a4056 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0101.g4056 ⟨a4055, a4051, trivial⟩

theorem a4057 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0101.g4057 ⟨trivial, a4056, trivial⟩

theorem a4058 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0101.g4058 ⟨trivial, trivial, trivial⟩

theorem a4059 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0101.g4059 ⟨trivial, a4058, trivial⟩

theorem a4060 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0101.g4060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4061 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0101.g4061 ⟨a4060, a4059, trivial, trivial⟩

theorem a4062 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0101.g4062 ⟨trivial, trivial, trivial, trivial⟩

theorem a4063 : GoodAt (mkPar 11 5) tab11 [0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0101.g4063 ⟨trivial, trivial, trivial, trivial⟩

theorem a4064 : GoodAt (mkPar 11 5) tab11 [1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0101.g4064 ⟨trivial, a4063, trivial⟩

theorem a4065 : GoodAt (mkPar 11 5) tab11 [4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0101.g4065 ⟨trivial, a4064, a4062, trivial⟩

theorem a4066 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0101.g4066 ⟨trivial, trivial, trivial, trivial⟩

theorem a4067 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0101.g4067 ⟨trivial, a4066, trivial⟩

theorem a4068 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0101.g4068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4069 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0101.g4069 ⟨a4068, a4067, a4065, trivial, trivial, trivial, a4061, trivial⟩

theorem a4070 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0101.g4070 ⟨a4069, a4057, a4044, a4034, trivial⟩

theorem a4071 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0101.g4071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4072 : GoodAt (mkPar 11 5) tab11 [1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0101.g4072 ⟨trivial, a4071, trivial⟩

theorem a4073 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0101.g4073 ⟨a4072, a4070, trivial⟩

theorem a4074 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0101.g4074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4075 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0101.g4075 ⟨a4074, trivial, trivial⟩

theorem a4076 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0101.g4076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4077 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0101.g4077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4078 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0101.g4078 ⟨a4077, trivial, trivial⟩

theorem a4079 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0101.g4079 ⟨trivial, a4078, trivial⟩

theorem a4080 : GoodAt (mkPar 11 5) tab11 [4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0102.g4080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4081 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0102.g4081 ⟨a4080, a4079, a4076, trivial, a4075, trivial⟩

theorem a4082 : GoodAt (mkPar 11 5) tab11 [4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0102.g4082 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4083 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0102.g4083 ⟨trivial, trivial, trivial, trivial⟩

theorem a4084 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0102.g4084 ⟨trivial, trivial, trivial, a4083, trivial⟩

theorem a4085 : GoodAt (mkPar 11 5) tab11 [5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0102.g4085 ⟨trivial, trivial, a4084, trivial⟩

theorem a4086 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0102.g4086 ⟨trivial, trivial, trivial, trivial⟩

theorem a4087 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4087 ⟨trivial, a4086, trivial⟩

theorem a4088 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4088 ⟨trivial, a4087, trivial⟩

theorem a4089 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0102.g4089 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4090 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0102.g4090 ⟨a4089, a4088, trivial⟩

theorem a4091 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4091 ⟨trivial, a4090, trivial⟩

theorem a4092 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0102.g4092 ⟨trivial, trivial, trivial, trivial⟩

theorem a4093 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4093 ⟨trivial, a4092, trivial⟩

theorem a4094 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block0102.g4094 ⟨trivial, a4093, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4095 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0102.g4095 ⟨a4094, a4091, trivial, trivial⟩

theorem a4096 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0102.g4096 ⟨trivial, trivial, trivial⟩

theorem a4097 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4097 ⟨trivial, a4096, trivial⟩

theorem a4098 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0102.g4098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4099 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0102.g4099 ⟨a4098, a4097, trivial, trivial⟩

theorem a4100 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4100 ⟨trivial, a4099, trivial⟩

theorem a4101 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0102.g4101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4102 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0102.g4102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4103 : GoodAt (mkPar 11 5) tab11 [6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4103 ⟨trivial, a4102, trivial⟩

theorem a4104 : GoodAt (mkPar 11 5) tab11 [4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block0102.g4104 ⟨trivial, a4103, trivial, trivial, trivial, trivial, trivial, a4101, trivial⟩

theorem a4105 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0102.g4105 ⟨a4104, a4100, trivial, trivial, a4095, trivial⟩

theorem a4106 : GoodAt (mkPar 11 5) tab11 [6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4106 ⟨trivial, a4105, trivial⟩

theorem a4107 : GoodAt (mkPar 11 5) tab11 [0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0102.g4107 ⟨trivial, trivial, trivial, trivial⟩

theorem a4108 : GoodAt (mkPar 11 5) tab11 [0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0102.g4108 ⟨trivial, trivial, trivial, trivial, trivial, a4107, trivial⟩

theorem a4109 : GoodAt (mkPar 11 5) tab11 [0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0102.g4109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4110 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0102.g4110 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4111 : GoodAt (mkPar 11 5) tab11 [4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4111 ⟨trivial, a4110, trivial⟩

theorem a4112 : GoodAt (mkPar 11 5) tab11 [0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0102.g4112 ⟨trivial, a4111, trivial, trivial, trivial, a4109, trivial⟩

theorem a4113 : GoodAt (mkPar 11 5) tab11 [8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4113 ⟨trivial, a4112, trivial⟩

theorem a4114 : GoodAt (mkPar 11 5) tab11 [9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block0102.g4114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4115 : GoodAt (mkPar 11 5) tab11 [7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 254 Block0102.g4115 ⟨a4114, a4113, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a4108, trivial⟩

theorem a4116 : GoodAt (mkPar 11 5) tab11 [4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0102.g4116 ⟨a4115, a4106, a4085, a4082, trivial, trivial, trivial, a4081, trivial⟩

theorem a4117 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0102.g4117 ⟨a4116, a4073, a4014, a4010, a4006, trivial⟩

theorem a4118 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0102.g4118 ⟨trivial, trivial, trivial⟩

theorem a4119 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0102.g4119 ⟨trivial, a4118, trivial⟩

theorem a4120 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4120 ⟨trivial, a4119, trivial⟩

theorem a4121 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0103.g4121 ⟨trivial, trivial, trivial⟩

theorem a4122 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0103.g4122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4123 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0103.g4123 ⟨a4122, trivial, a4121, trivial⟩

theorem a4124 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0103.g4124 ⟨trivial, trivial, trivial⟩

theorem a4125 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0103.g4125 ⟨trivial, trivial, trivial⟩

theorem a4126 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4126 ⟨trivial, a4125, trivial⟩

theorem a4127 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0103.g4127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4128 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0103.g4128 ⟨trivial, trivial, trivial, trivial, trivial, a4127, trivial⟩

theorem a4129 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0103.g4129 ⟨a4128, a4126, a4124, trivial, trivial, a4123, trivial⟩

theorem a4130 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0103.g4130 ⟨a4129, a4120, trivial, trivial⟩

theorem a4131 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4131 ⟨trivial, a4130, trivial⟩

theorem a4132 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0103.g4132 ⟨trivial, trivial, trivial, trivial⟩

theorem a4133 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0103.g4133 ⟨a4132, a4131, trivial⟩

theorem a4134 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0103.g4134 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4135 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4135 ⟨trivial, a4134, trivial⟩

theorem a4136 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0103.g4136 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4137 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4137 ⟨trivial, a4136, trivial⟩

theorem a4138 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0103.g4138 ⟨trivial, trivial, a4137, trivial⟩

theorem a4139 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0103.g4139 ⟨trivial, trivial, trivial, trivial⟩

theorem a4140 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4140 ⟨trivial, a4139, trivial⟩

theorem a4141 : GoodAt (mkPar 11 5) tab11 [7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0103.g4141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4142 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0103.g4142 ⟨a4141, a4140, trivial, trivial, trivial, trivial, trivial, a4138, trivial⟩

theorem a4143 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block0103.g4143 ⟨a4142, trivial, a4135, trivial, trivial⟩

theorem a4144 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0103.g4144 ⟨trivial, trivial, trivial⟩

theorem a4145 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4145 ⟨trivial, a4144, trivial⟩

theorem a4146 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0103.g4146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4147 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0103.g4147 ⟨a4146, a4145, trivial, trivial, trivial⟩

theorem a4148 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4148 ⟨trivial, a4147, trivial⟩

theorem a4149 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4149 ⟨trivial, a4148, trivial⟩

theorem a4150 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0103.g4150 ⟨trivial, trivial, trivial, trivial⟩

theorem a4151 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0103.g4151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4152 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0103.g4152 ⟨a4151, a4150, trivial, trivial⟩

theorem a4153 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4153 ⟨trivial, a4152, trivial⟩

theorem a4154 : GoodAt (mkPar 11 5) tab11 [0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0103.g4154 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4155 : GoodAt (mkPar 11 5) tab11 [5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0103.g4155 ⟨trivial, trivial, trivial⟩

theorem a4156 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0103.g4156 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4157 : GoodAt (mkPar 11 5) tab11 [6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0103.g4157 ⟨trivial, a4156, trivial⟩

theorem a4158 : GoodAt (mkPar 11 5) tab11 [6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block0103.g4158 ⟨trivial, a4157, a4155, trivial, trivial, trivial, trivial, a4154, trivial⟩

theorem a4159 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0103.g4159 ⟨a4158, a4153, a4149, trivial, trivial, trivial, a4143, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
