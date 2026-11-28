module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0104
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0105
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0106
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0107
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0025

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a4160 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0104.g4160 ⟨a4159, a4157, a4154, trivial, trivial, a4153, trivial⟩

theorem a4161 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0104.g4161 ⟨a4160, a4150, trivial⟩

theorem a4162 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4162 ⟨trivial, a4161, trivial⟩

theorem a4163 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0104.g4163 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4164 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4164 ⟨trivial, a4163, trivial⟩

theorem a4165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0104.g4165 ⟨trivial, a4164, trivial, trivial⟩

theorem a4166 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4166 ⟨trivial, a4165, trivial⟩

theorem a4167 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0104.g4167 ⟨trivial, trivial, a4166, trivial⟩

theorem a4168 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0104.g4168 ⟨trivial, trivial, trivial⟩

theorem a4169 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0104.g4169 ⟨trivial, trivial, a4168, trivial⟩

theorem a4170 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4170 ⟨trivial, a4169, trivial⟩

theorem a4171 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0104.g4171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4172 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0104.g4172 ⟨a4171, a4170, trivial, a4167, trivial⟩

theorem a4173 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4173 ⟨trivial, trivial, trivial, trivial⟩

theorem a4174 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4174 ⟨trivial, a4173, trivial⟩

theorem a4175 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0104.g4175 ⟨trivial, a4174, trivial, trivial⟩

theorem a4176 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0104.g4176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4177 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4177 ⟨trivial, a4176, trivial⟩

theorem a4178 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4178 ⟨trivial, a4177, trivial⟩

theorem a4179 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0104.g4179 ⟨trivial, trivial, trivial⟩

theorem a4180 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4180 ⟨trivial, a4179, trivial⟩

theorem a4181 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4181 ⟨trivial, a4180, trivial⟩

theorem a4182 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0104.g4182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4183 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0104.g4183 ⟨a4182, a4181, a4178, trivial⟩

theorem a4184 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4184 ⟨trivial, a4183, trivial⟩

theorem a4185 : GoodAt (mkPar 12 5) tab12 [0, 9, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0104.g4185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4186 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0104.g4186 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a4185, trivial⟩

theorem a4187 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 222 Block0104.g4187 ⟨a4186, a4184, trivial, trivial, a4175, trivial, trivial, trivial, trivial, a4172, trivial⟩

theorem a4188 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0104.g4188 ⟨a4187, a4162, a4140, a4131, trivial, trivial, a4125, trivial⟩

theorem a4189 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0104.g4189 ⟨a4188, trivial, trivial⟩

theorem a4190 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0104.g4190 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0104.g4191 ⟨a4190, trivial, trivial⟩

theorem a4192 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4192 ⟨trivial, a4191, trivial⟩

theorem a4193 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4193 ⟨trivial, trivial, trivial, trivial⟩

theorem a4194 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0104.g4194 ⟨trivial, a4193, trivial⟩

theorem a4195 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4195 ⟨trivial, trivial, trivial, trivial⟩

theorem a4196 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0104.g4196 ⟨trivial, trivial, trivial, trivial, trivial, a4195, trivial⟩

theorem a4197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0104.g4197 ⟨a4196, trivial, trivial, trivial, a4194, trivial⟩

theorem a4198 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0104.g4198 ⟨a4197, a4192, trivial⟩

theorem a4199 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0104.g4199 ⟨trivial, trivial, trivial, trivial⟩

theorem a4200 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4200 ⟨trivial, a4199, trivial⟩

theorem a4201 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4201 ⟨trivial, trivial, trivial, trivial⟩

theorem a4202 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4202 ⟨trivial, a4201, trivial⟩

theorem a4203 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4203 ⟨trivial, a4202, trivial⟩

theorem a4204 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4204 ⟨trivial, trivial, trivial, trivial⟩

theorem a4205 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0105.g4205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4204, trivial⟩

theorem a4206 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0105.g4206 ⟨a4205, a4203, a4200, trivial⟩

theorem a4207 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0105.g4207 ⟨trivial, trivial, trivial⟩

theorem a4208 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4208 ⟨trivial, trivial, trivial, trivial⟩

theorem a4209 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4209 ⟨trivial, a4208, trivial⟩

theorem a4210 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4210 ⟨trivial, trivial, trivial, trivial⟩

theorem a4211 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4211 ⟨trivial, trivial, trivial, trivial⟩

theorem a4212 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4212 ⟨trivial, a4211, trivial⟩

theorem a4213 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0105.g4213 ⟨trivial, a4212, trivial, a4210, trivial⟩

theorem a4214 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4215 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4215 ⟨trivial, a4214, trivial⟩

theorem a4216 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0105.g4216 ⟨trivial, a4215, trivial, trivial, trivial, trivial, a4213, trivial⟩

theorem a4217 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0105.g4217 ⟨a4216, a4209, a4207, trivial, trivial, a4206, trivial⟩

theorem a4218 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0105.g4218 ⟨a4217, a4198, trivial⟩

theorem a4219 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0105.g4219 ⟨trivial, trivial, trivial⟩

theorem a4220 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4220 ⟨trivial, a4219, trivial⟩

theorem a4221 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0105.g4221 ⟨a4220, a4218, trivial⟩

theorem a4222 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0105.g4222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4223 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0105.g4223 ⟨a4222, trivial, trivial⟩

theorem a4224 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0105.g4224 ⟨trivial, trivial, trivial, trivial⟩

theorem a4225 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0105.g4225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a4224, trivial⟩

theorem a4226 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0105.g4226 ⟨a4225, trivial, a4223, trivial⟩

theorem a4227 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0105.g4227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4228 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0105.g4228 ⟨a4227, trivial, trivial, trivial⟩

theorem a4229 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0105.g4229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4230 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0105.g4230 ⟨a4229, trivial, trivial, trivial⟩

theorem a4231 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4231 ⟨trivial, a4230, trivial⟩

theorem a4232 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4233 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4233 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4234 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4234 ⟨trivial, a4233, trivial⟩

theorem a4235 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0105.g4235 ⟨trivial, a4234, trivial, trivial, trivial, trivial, a4232, trivial⟩

theorem a4236 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0105.g4236 ⟨a4235, a4231, a4228, trivial⟩

theorem a4237 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0105.g4237 ⟨trivial, a4236, trivial⟩

theorem a4238 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4238 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4239 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0105.g4239 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4240 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4240 ⟨trivial, a4239, trivial⟩

theorem a4241 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0106.g4241 ⟨trivial, a4240, trivial, trivial, trivial, trivial, trivial, a4238, trivial⟩

theorem a4242 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0106.g4242 ⟨a4241, a4237, trivial, trivial, trivial, trivial, a4226, trivial⟩

theorem a4243 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0106.g4243 ⟨a4242, a4221, trivial, trivial⟩

theorem a4244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4244 ⟨trivial, trivial, trivial⟩

theorem a4245 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4245 ⟨trivial, a4244, trivial⟩

theorem a4246 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0106.g4246 ⟨trivial, a4245, trivial, trivial⟩

theorem a4247 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4247 ⟨trivial, a4246, trivial⟩

theorem a4248 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0106.g4248 ⟨a4247, a4243, trivial⟩

theorem a4249 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4249 ⟨trivial, trivial, trivial⟩

theorem a4250 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4250 ⟨trivial, a4249, trivial⟩

theorem a4251 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0106.g4251 ⟨trivial, a4250, trivial, trivial⟩

theorem a4252 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4252 ⟨trivial, trivial, trivial⟩

theorem a4253 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4253 ⟨trivial, a4252, trivial⟩

theorem a4254 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0106.g4254 ⟨trivial, a4253, trivial, trivial⟩

theorem a4255 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4255 ⟨trivial, a4254, trivial⟩

theorem a4256 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0106.g4256 ⟨trivial, a4255, a4251, trivial⟩

theorem a4257 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0106.g4257 ⟨a4256, a4248, trivial⟩

theorem a4258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0106.g4258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0106.g4259 ⟨a4258, trivial, trivial⟩

theorem a4260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4260 ⟨trivial, a4259, trivial⟩

theorem a4261 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4261 ⟨trivial, trivial, trivial⟩

theorem a4262 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0106.g4262 ⟨trivial, trivial, trivial, trivial, a4261, trivial⟩

theorem a4263 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0106.g4263 ⟨a4262, a4260, trivial⟩

theorem a4264 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0106.g4264 ⟨trivial, trivial, trivial⟩

theorem a4265 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0106.g4265 ⟨trivial, trivial, a4264, trivial⟩

theorem a4266 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0106.g4266 ⟨trivial, trivial, trivial, trivial⟩

theorem a4267 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4267 ⟨trivial, a4266, trivial⟩

theorem a4268 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0106.g4268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4269 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0106.g4269 ⟨a4268, a4267, trivial, trivial, trivial, trivial, a4265, trivial⟩

theorem a4270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0106.g4270 ⟨a4269, trivial, a4263, trivial⟩

theorem a4271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0106.g4271 ⟨trivial, trivial, trivial, trivial⟩

theorem a4272 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4272 ⟨trivial, a4271, trivial⟩

theorem a4273 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0106.g4273 ⟨trivial, a4272, trivial, trivial⟩

theorem a4274 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4274 ⟨trivial, a4273, trivial⟩

theorem a4275 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0106.g4275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4276 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0106.g4276 ⟨a4275, trivial, trivial⟩

theorem a4277 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0106.g4277 ⟨trivial, a4276, trivial⟩

theorem a4278 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0106.g4278 ⟨trivial, a4277, trivial, trivial⟩

theorem a4279 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0106.g4279 ⟨trivial, trivial, trivial, trivial⟩

theorem a4280 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4280 ⟨trivial, a4279, trivial⟩

theorem a4281 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0107.g4281 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4282 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0107.g4282 ⟨a4281, a4280, trivial⟩

theorem a4283 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4283 ⟨trivial, trivial, trivial, trivial⟩

theorem a4284 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4284 ⟨trivial, trivial, trivial, trivial⟩

theorem a4285 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4285 ⟨trivial, a4284, trivial⟩

theorem a4286 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0107.g4286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4287 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0107.g4287 ⟨a4286, a4285, trivial, trivial, trivial, a4283, trivial⟩

theorem a4288 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0107.g4288 ⟨a4287, a4282, trivial⟩

theorem a4289 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4289 ⟨trivial, a4288, trivial⟩

theorem a4290 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4290 ⟨trivial, trivial, trivial, trivial⟩

theorem a4291 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4291 ⟨trivial, trivial, trivial, trivial⟩

theorem a4292 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4292 ⟨trivial, a4291, trivial⟩

theorem a4293 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0107.g4293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4294 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0107.g4294 ⟨a4293, a4292, trivial, a4290, trivial⟩

theorem a4295 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4295 ⟨trivial, trivial, trivial, trivial⟩

theorem a4296 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4296 ⟨trivial, trivial, trivial, trivial⟩

theorem a4297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4297 ⟨trivial, trivial, trivial, trivial⟩

theorem a4298 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4298 ⟨trivial, a4297, trivial⟩

theorem a4299 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0107.g4299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4300 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0107.g4300 ⟨a4299, a4298, a4296, trivial⟩

theorem a4301 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4301 ⟨trivial, a4300, trivial⟩

theorem a4302 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0107.g4302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4303 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 94 Block0107.g4303 ⟨a4302, a4301, trivial, a4295, trivial, trivial, trivial, trivial, a4294, trivial⟩

theorem a4304 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0107.g4304 ⟨a4303, a4289, a4278, a4274, trivial, trivial, a4270, trivial⟩

theorem a4305 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0107.g4305 ⟨a4304, trivial, trivial⟩

theorem a4306 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0107.g4306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4307 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0107.g4307 ⟨a4306, trivial, trivial⟩

theorem a4308 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4308 ⟨trivial, a4307, trivial⟩

theorem a4309 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0107.g4309 ⟨a4308, a4305, trivial⟩

theorem a4310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0107.g4310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4311 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0107.g4311 ⟨trivial, trivial, trivial, trivial, trivial, a4310, trivial⟩

theorem a4312 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0107.g4312 ⟨a4311, trivial, trivial⟩

theorem a4313 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4313 ⟨trivial, a4312, trivial⟩

theorem a4314 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0107.g4314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4315 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0107.g4315 ⟨a4314, a4313, trivial⟩

theorem a4316 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0107.g4316 ⟨trivial, trivial, trivial, trivial⟩

theorem a4317 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0107.g4317 ⟨trivial, a4316, trivial⟩

theorem a4318 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0107.g4318 ⟨trivial, trivial, a4317, trivial⟩

theorem a4319 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0107.g4319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
